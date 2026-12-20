/-
  The smaller steps of *More than Loops* (`notes/loops/more-than-loops.md`): when the loss counts
  what has to be given up (Proposition 9), where a wrong claim shows (Proposition 10), and the
  size of the majority cycle as an obstruction (Proposition 16 (c)).

  **Proposition 9.** `n` contexts, in each a lottery `e i` on the values that lives on a set `S i`
  of allowed ones. `X` is a finite type of assignments, `v x i` what the assignment x shows in the
  context i, and every assignment shows an allowed value in at most n − d contexts. A whole is a
  lottery `l` on the assignments, `shown v l i` what it shows in the context i.

  * `loss_gap`: the summed divergence is at least n log (n/(n − d)) plus the sum of the squares
    (√(c q) − √e)² over the allowed values, with c = n/(n − d). It is the bound
    `LoopMeasures.loss_ge_missed` with what the inequality log t ≤ t − 1 leaves over.
  * `loss_eq_iff`: so a whole has the loss n log (n/(n − d)) exactly when it shows (n − d)/n times
    `e i` on the allowed values of every context: it misses each with the chance d/n and shows
    `e i` where it does not miss.
  * `prop9`: **Proposition 9**, for the least loss as an infimum. Wholes come as near to the bound
    as one likes exactly when one of them is of this kind. The limit is taken by the compactness
    of the lotteries, through the continuous remainder in `loss_gap`.

  The note has the uniform lottery on the allowed values; any lottery that lives on them will do.

  **Proposition 10.** `tot c o a b d` is the total of the set of four o, a, b, d, the signed sum
  of the claims on its triples. The claims come from margins but for the triple `T`, where
  they are off by s or −s, as the order of the triple has it.

  * `total_wrong`: on four different alternatives the total is s or −s if they contain `T`, and
    zero if not.
  * `named`: with five or more alternatives, the members of `T` are those that lie in every set of
    four whose total fails.

  **Proposition 16 (c).** For a one-to-one map σ of a finite set, with the claim that x stands
  above σ x by at least δ (the majority cycle is the rotation of three):

  * `cycle_size`: when every claim is lowered by t there are heights exactly when δ ≤ t.
  * `above_size`: for the claims "above" without a step, lowered by t, there are heights exactly
    when 0 < t. So the least amount is zero and is not enough.
-/
module

public import Mathlib
public import Loops.LoopMeasures
public import Loops.MoreThanLoops

@[expose] public section

open Finset

namespace MissedContexts

/-! ### Proposition 9 -/

section Loss

open LoopMeasures

variable {A : Type*} [Fintype A]

lemma log_le_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ t - 1 - (√t - 1) ^ 2 := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at h1
  nlinarith [Real.sq_sqrt ht.le]

/-- One context: what the divergence has above the bound. -/
theorem div_gap [DecidableEq A] {e q : A → ℝ} (he : ∀ a, 0 ≤ e a) (h1 : ∑ a, e a = 1)
    (hq : ∀ a, 0 ≤ q a) (hpos : ∀ a, 0 < e a → 0 < q a) (S : Finset A)
    (hS : ∀ a, a ∉ S → e a = 0) {c : ℝ} (hc : 0 < c) :
    Real.log c + 1 - c * ∑ a ∈ S, q a + ∑ a ∈ S, (√(c * q a) - √(e a)) ^ 2 ≤ div e q := by
  have hterm : ∀ a ∈ S, e a * (Real.log c + 1) - c * q a + (√(c * q a) - √(e a)) ^ 2 ≤
      e a * Real.log (e a / q a) := by
    intro a _
    rcases (he a).eq_or_lt with h0 | h0
    · rw [← h0]
      simp [Real.sq_sqrt (mul_nonneg hc.le (hq a))]
    · have hqa := hpos a h0
      have hl := log_le_sqrt (show 0 < c * q a / e a by positivity)
      rw [Real.log_div (by positivity) h0.ne', Real.log_mul hc.ne' hqa.ne'] at hl
      rw [Real.log_div h0.ne' hqa.ne']
      have h2 := mul_le_mul_of_nonneg_left hl h0.le
      have e2 : e a * (c * q a / e a - 1 - (√(c * q a / e a) - 1) ^ 2) =
          c * q a - e a - (√(c * q a) - √(e a)) ^ 2 := by
        rw [Real.sqrt_div (by positivity)]
        have hs : √(e a) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
        have hs2 : √(e a) ^ 2 = e a := Real.sq_sqrt h0.le
        have : e a * (√(c * q a) / √(e a) - 1) ^ 2 = (√(c * q a) - √(e a)) ^ 2 := by
          conv_lhs => rw [← hs2]
          rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
          field_simp
        rw [mul_sub, this]
        field_simp
      rw [e2] at h2
      nlinarith
  have hsum : div e q = ∑ a ∈ S, e a * Real.log (e a / q a) :=
    (sum_subset (subset_univ S) fun a _ ha => by rw [hS a ha, zero_mul]).symm
  have h1S : ∑ a ∈ S, e a = 1 := by
    rw [← h1]; exact sum_subset (subset_univ S) fun a _ ha => hS a ha
  rw [hsum]
  refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, h1S, ← mul_sum]
  ring

variable {n d : ℕ}

/-- What is left over in the bound. -/
noncomputable def rest (c : ℝ) (S : Fin n → Finset A) (e q : Fin n → A → ℝ) : ℝ :=
  ∑ i, ∑ a ∈ S i, (√(c * q i a) - √(e i a)) ^ 2

theorem loss_gap [DecidableEq A] (hd : d < n) {e q : Fin n → A → ℝ}
    (he : ∀ i a, 0 ≤ e i a) (h1 : ∀ i, ∑ a, e i a = 1) (hq : ∀ i a, 0 ≤ q i a)
    (hpos : ∀ i a, 0 < e i a → 0 < q i a) (S : Fin n → Finset A)
    (hS : ∀ i a, a ∉ S i → e i a = 0) (hmiss : ∑ i, ∑ a ∈ S i, q i a ≤ n - d) :
    n * Real.log (n / (n - d)) + rest (n / (n - d)) S e q ≤ ∑ i, div (e i) (q i) := by
  have hn1 : (0 : ℝ) < n - d := by
    have : (d : ℝ) < n := by exact_mod_cast hd
    linarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hc : (0 : ℝ) < n / (n - d) := div_pos hn0 hn1
  refine le_trans ?_ (sum_le_sum fun i _ =>
    div_gap (he i) (h1 i) (hq i) (hpos i) (S i) (hS i) hc)
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  have : (n : ℝ) / (n - d) * ∑ i, ∑ a ∈ S i, q i a ≤ n := by
    calc (n : ℝ) / (n - d) * ∑ i, ∑ a ∈ S i, q i a ≤ n / (n - d) * (n - d) :=
          mul_le_mul_of_nonneg_left hmiss hc.le
      _ = n := by field_simp
  unfold rest
  linarith

omit [Fintype A] in
lemma rest_nonneg (c : ℝ) (S : Fin n → Finset A) (e q : Fin n → A → ℝ) : 0 ≤ rest c S e q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype A] in
lemma rest_eq_zero {c : ℝ} (hc : 0 < c) {S : Fin n → Finset A} {e q : Fin n → A → ℝ}
    (he : ∀ i a, 0 ≤ e i a) (hq : ∀ i a, 0 ≤ q i a) (h : rest c S e q = 0) (i : Fin n) (a : A)
    (ha : a ∈ S i) : q i a = e i a / c := by
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun _ _ => sq_nonneg _).1 h i
    (mem_univ i)
  have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 a ha
  have h3 : √(c * q i a) = √(e i a) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  rw [Real.sqrt_inj (mul_nonneg hc.le (hq i a)) (he i a)] at h3
  rw [← h3]; field_simp

/-- The loss is the bound exactly when every context is missed with the chance d/n and shown as
it is otherwise. -/
theorem loss_eq_iff [DecidableEq A] (hd : d < n) {e q : Fin n → A → ℝ}
    (he : ∀ i a, 0 ≤ e i a) (h1 : ∀ i, ∑ a, e i a = 1) (hq : ∀ i a, 0 ≤ q i a)
    (hpos : ∀ i a, 0 < e i a → 0 < q i a) (S : Fin n → Finset A)
    (hS : ∀ i a, a ∉ S i → e i a = 0) (hmiss : ∑ i, ∑ a ∈ S i, q i a ≤ n - d) :
    ∑ i, div (e i) (q i) = n * Real.log (n / (n - d)) ↔
      ∀ i, ∀ a ∈ S i, q i a = (n - d) / n * e i a := by
  have hn1 : (0 : ℝ) < n - d := by
    have : (d : ℝ) < n := by exact_mod_cast hd
    linarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hc : (0 : ℝ) < n / (n - d) := div_pos hn0 hn1
  constructor
  · intro h i a ha
    have hg := loss_gap hd he h1 hq hpos S hS hmiss
    rw [rest_eq_zero hc he hq (le_antisymm (by linarith) (rest_nonneg _ _ _ _)) i a ha]
    field_simp
  · intro h
    have key : ∀ i, div (e i) (q i) = Real.log (n / (n - d)) := fun i => by
      have : ∀ a, e i a * Real.log (e i a / q i a) = e i a * Real.log (n / (n - d)) := fun a => by
        rcases (he i a).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have ha : a ∈ S i := by
            by_contra hn
            exact h0.ne' (hS i a hn)
          have e1 : e i a / q i a = n / (n - d) := by
            rw [h i a ha]; field_simp
          rw [e1]
      unfold div
      rw [sum_congr rfl fun a _ => this a, ← sum_mul, h1 i, one_mul]
    simp [key]

variable {X : Type*} [Fintype X]

/-- The lotteries on a finite type. -/
def Lot (X : Type*) [Fintype X] : Set (X → ℝ) := {l | (∀ x, 0 ≤ l x) ∧ ∑ x, l x = 1}

lemma isCompact_Lot : IsCompact (Lot X) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : X => isCompact_Icc (a := (0 : ℝ))
    (b := 1)) ?_ fun l hl x _ => ⟨hl.1 x, ?_⟩
  · have h : Lot X = (⋂ x, {l : X → ℝ | 0 ≤ l x}) ∩ {l | ∑ x, l x = 1} := by
      ext l; simp [Lot]
    rw [h]
    refine (isClosed_iInter fun x => ?_).inter ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← hl.2]
    exact single_le_sum (fun y _ => hl.1 y) (mem_univ x)

variable [DecidableEq A]

/-- What the whole `l` shows in the context `i`. -/
def shown (v : X → Fin n → A) (l : X → ℝ) (i : Fin n) (a : A) : ℝ :=
  ∑ x, if v x i = a then l x else 0

omit [Fintype A] in
lemma shown_nonneg {v : X → Fin n → A} {l : X → ℝ} (hl : l ∈ Lot X) (i : Fin n) (a : A) :
    0 ≤ shown v l i a := sum_nonneg fun x _ => by split_ifs; exacts [hl.1 x, le_rfl]

omit [Fintype A] in
/-- If no assignment satisfies more than n − d contexts, neither does a whole on average. -/
lemma shown_miss {v : X → Fin n → A} {S : Fin n → Finset A}
    (hv : ∀ x, (univ.filter fun i => v x i ∈ S i).card + d ≤ n) {l : X → ℝ}
    (hl : l ∈ Lot X) : ∑ i, ∑ a ∈ S i, shown v l i a ≤ n - d := by
  have e1 : ∀ i, ∑ a ∈ S i, shown v l i a = ∑ x, if v x i ∈ S i then l x else 0 := fun i => by
    unfold shown
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [sum_ite_eq]
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ x, (∑ i, if v x i ∈ S i then l x else 0) ≤ l x * (n - d) := fun x => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hl.1 x)
    have : ((univ.filter fun i => v x i ∈ S i).card : ℝ) + d ≤ n := by exact_mod_cast hv x
    linarith
  calc _ ≤ ∑ x, l x * ((n : ℝ) - d) := sum_le_sum fun x _ => e2 x
    _ = n - d := by rw [← sum_mul, hl.2, one_mul]

/-- **Proposition 9.** Wholes come as near to the bound n log (n/(n − d)) as one likes exactly
when one of them misses every context with the chance d/n and shows it as it is otherwise. -/
theorem prop9 (hd : d < n) {e : Fin n → A → ℝ} (he : ∀ i a, 0 ≤ e i a)
    (h1 : ∀ i, ∑ a, e i a = 1) {S : Fin n → Finset A} (hS : ∀ i a, a ∉ S i → e i a = 0)
    {v : X → Fin n → A} (hv : ∀ x, (univ.filter fun i => v x i ∈ S i).card + d ≤ n) :
    (∀ δ > 0, ∃ l ∈ Lot X, (∀ i a, 0 < e i a → 0 < shown v l i a) ∧
      ∑ i, div (e i) (shown v l i) < n * Real.log (n / (n - d)) + δ) ↔
      ∃ l ∈ Lot X, ∀ i, ∀ a ∈ S i, shown v l i a = (n - d) / n * e i a := by
  have hn1 : (0 : ℝ) < n - d := by
    have : (d : ℝ) < n := by exact_mod_cast hd
    linarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hc : (0 : ℝ) < n / (n - d) := div_pos hn0 hn1
  constructor
  · intro h
    have hcont : Continuous fun l : X → ℝ => rest (n / (n - d)) S e (shown v l) := by
      unfold rest shown
      have h (i : Fin n) (a : A) (x : X) :
          Continuous fun l : X → ℝ => if v x i = a then l x else 0 := by
        split_ifs <;> fun_prop
      fun_prop
    obtain ⟨l₀, hl₀, -⟩ := h 1 one_pos
    obtain ⟨l, hl, hmin⟩ := isCompact_Lot.exists_isMinOn ⟨l₀, hl₀⟩ hcont.continuousOn
    have hzero : rest (n / (n - d)) S e (shown v l) = 0 := by
      refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (rest_nonneg _ _ _ _)
      obtain ⟨l', hl', hpos, hlt⟩ := h δ hδ
      have hg := loss_gap hd he h1 (shown_nonneg hl') hpos S hS (shown_miss hv hl')
      have := isMinOn_iff.1 hmin l' hl'
      linarith
    refine ⟨l, hl, fun i a ha => ?_⟩
    rw [rest_eq_zero hc he (shown_nonneg hl) hzero i a ha]
    field_simp
  · rintro ⟨l, hl, h⟩ δ hδ
    have hpos : ∀ i a, 0 < e i a → 0 < shown v l i a := fun i a h0 => by
      have ha : a ∈ S i := by
        by_contra hn
        exact h0.ne' (hS i a hn)
      rw [h i a ha]; positivity
    refine ⟨l, hl, hpos, ?_⟩
    rw [(loss_eq_iff hd he h1 (shown_nonneg hl) hpos S hS (shown_miss hv hl)).2 h]
    linarith

end Loss

/-! ### Proposition 10 -/

section Named

variable {X A : Type*} [DecidableEq X] [AddCommGroup A]

/-- The total of a set of four: the signed sum of the claims on its triples. -/
def tot (c : X → X → X → A) (o a b d : X) : A := c a b d - c o a b - c o b d - c o d a

/-- **Proposition 10**: the totals of the sets of four through the wrong triple fail, by the amount
of the fault, and no others. -/
theorem total_wrong {c : X → X → X → A} {m : X → X → A} (hm : ∀ a b, m b a = -m a b)
    {T : Finset X} (hT : T.card = 3) {s : A}
    (hin : ∀ x y z, ({x, y, z} : Finset X) = T →
      c x y z = m x y + m y z + m z x + s ∨ c x y z = m x y + m y z + m z x - s)
    (hout : ∀ x y z, ({x, y, z} : Finset X) ≠ T → c x y z = m x y + m y z + m z x)
    {o a b d : X} (h4 : ({o, a, b, d} : Finset X).card = 4) :
    (T ⊆ {o, a, b, d} → tot c o a b d = s ∨ tot c o a b d = -s) ∧
      (¬ T ⊆ {o, a, b, d} → tot c o a b d = 0) := by
  have base : (m a b + m b d + m d a) - (m o a + m a b + m b o) - (m o b + m b d + m d o) -
      (m o d + m d a + m a o) = 0 := by
    rw [hm o b, hm o d, hm o a]; abel
  have out : ∀ w x y z, w ∉ T → w ∈ ({x, y, z} : Finset X) → c x y z = m x y + m y z + m z x :=
    fun w x y z hw hx => hout x y z fun h => hw (h ▸ hx)
  constructor
  · intro hsub
    obtain ⟨w, hw, hwT⟩ := exists_mem_notMem_of_card_lt_card (s := T)
      (t := ({o, a, b, d} : Finset X)) (by omega)
    have hTe : T = ({o, a, b, d} : Finset X).erase w := by
      refine eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun h => hwT (h ▸ hx), hsub hx⟩) ?_
      rw [card_erase_of_mem hw, h4, hT]
    -- the triple without w is T
    have is : ∀ x y z, ({x, y, z} : Finset X) ⊆ {o, a, b, d} → w ∉ ({x, y, z} : Finset X) →
        ({o, a, b, d} : Finset X) ⊆ insert w {x, y, z} → ({x, y, z} : Finset X) = T := by
      intro x y z h1 h2 h3
      rw [hTe]
      ext u
      rw [mem_erase]
      constructor
      · exact fun hu => ⟨fun h => h2 (h ▸ hu), h1 hu⟩
      · exact fun hu => (mem_insert.1 (h3 hu.2)).resolve_left hu.1
    have ne : o ≠ a ∧ o ≠ b ∧ o ≠ d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
      have few : ∀ x y z, ¬ ({o, a, b, d} : Finset X) ⊆ {x, y, z} := fun x y z h => by
        have := card_le_card h
        have := card_le_three (a := x) (b := y) (c := z)
        omega
      exact ⟨fun h => few a b d (by grind), fun h => few a b d (by grind),
        fun h => few a b d (by grind), fun h => few o b d (by grind),
        fun h => few o b d (by grind), fun h => few o a d (by grind)⟩
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne
    unfold tot
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [out w w a b hwT (by simp), out w w b d hwT (by simp), out w w d a hwT (by simp)]
      rcases hin a b d (is a b d (by grind) (by grind) (by grind)) with h | h <;> rw [h]
      · left; refine sub_eq_zero.1 ?_; rw [← base]; abel
      · right; refine sub_eq_zero.1 ?_; rw [← base]; abel
    · rw [out w w b d hwT (by simp), out w o w b hwT (by simp), out w o d w hwT (by simp)]
      rcases hin o b d (is o b d (by grind) (by grind) (by grind)) with h | h <;> rw [h]
      · right; refine sub_eq_zero.1 ?_; rw [← base]; abel
      · left; refine sub_eq_zero.1 ?_; rw [← base]; abel
    · rw [out w a w d hwT (by simp), out w o a w hwT (by simp), out w o w d hwT (by simp)]
      rcases hin o d a (is o d a (by grind) (by grind) (by grind)) with h | h <;> rw [h]
      · right; refine sub_eq_zero.1 ?_; rw [← base]; abel
      · left; refine sub_eq_zero.1 ?_; rw [← base]; abel
    · rw [out w a b w hwT (by simp), out w o b w hwT (by simp), out w o w a hwT (by simp)]
      rcases hin o a b (is o a b (by grind) (by grind) (by grind)) with h | h <;> rw [h]
      · right; refine sub_eq_zero.1 ?_; rw [← base]; abel
      · left; refine sub_eq_zero.1 ?_; rw [← base]; abel
  · intro hsub
    have no : ∀ x y z, ({x, y, z} : Finset X) ⊆ {o, a, b, d} →
        c x y z = m x y + m y z + m z x := fun x y z h => hout x y z fun he => hsub (he ▸ h)
    unfold tot
    rw [no a b d (by grind), no o a b (by grind), no o b d (by grind), no o d a (by grind)]
    exact base

/-- **Proposition 10**: with five or more alternatives the totals that fail name the triple. -/
theorem named [Fintype X] (h5 : 5 ≤ Fintype.card X) {c : X → X → X → A} {m : X → X → A}
    (hm : ∀ a b, m b a = -m a b) {T : Finset X} (hT : T.card = 3) {s : A} (hs : s ≠ 0)
    (hin : ∀ x y z, ({x, y, z} : Finset X) = T →
      c x y z = m x y + m y z + m z x + s ∨ c x y z = m x y + m y z + m z x - s)
    (hout : ∀ x y z, ({x, y, z} : Finset X) ≠ T → c x y z = m x y + m y z + m z x) (x : X) :
    x ∈ T ↔ ∀ o a b d, ({o, a, b, d} : Finset X).card = 4 → tot c o a b d ≠ 0 →
      x ∈ ({o, a, b, d} : Finset X) := by
  constructor
  · intro hx o a b d h4 ht
    by_contra hn
    exact ht ((total_wrong hm hT hin hout h4).2 fun h => hn (h hx))
  · intro h
    by_contra hx
    obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card (s := insert x T)
      (t := (univ : Finset X)) (by rw [card_insert_of_notMem hx, hT, card_univ]; omega)
    rw [mem_insert, not_or] at hy
    obtain ⟨t1, t2, t3, -, -, -, rfl⟩ := card_eq_three.1 hT
    have h4 : ({y, t1, t2, t3} : Finset X).card = 4 := by rw [card_insert_of_notMem hy.2, hT]
    have ht : tot c y t1 t2 t3 ≠ 0 := by
      rcases (total_wrong hm hT hin hout h4).1 (subset_insert _ _) with e | e <;> rw [e]
      · exact hs
      · exact neg_ne_zero.2 hs
    rcases mem_insert.1 (h y t1 t2 t3 h4 ht) with e | e
    · exact hy.1 e.symm
    · exact hx e

end Named

/-! ### Proposition 16 (c) -/

section Size

variable {X : Type*} [Fintype X] [Nonempty X]

omit [Nonempty X] in
lemma chain_zero (σ : Equiv.Perm X) (h : X → ℝ) : ∑ x, (h x - h (σ x)) = 0 := by
  rw [sum_sub_distrib, Equiv.sum_comp σ h, sub_self]

/-- **Proposition 16 (c), steps of at least δ**: the size of a closed chain of claims is δ. -/
theorem cycle_size (σ : Equiv.Perm X) (δ t : ℝ) :
    (∃ h : X → ℝ, ∀ x, δ - t ≤ h x - h (σ x)) ↔ δ ≤ t := by
  constructor
  · rintro ⟨h, hh⟩
    have h1 : ∑ _x : X, (δ - t) ≤ ∑ x, (h x - h (σ x)) := sum_le_sum fun x _ => hh x
    rw [chain_zero, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    by_contra hn
    have := mul_pos h2 (show 0 < δ - t by linarith)
    linarith
  · intro h
    exact ⟨fun _ => 0, fun _ => by simpa using h⟩

/-- **Proposition 16 (c), "above" in full**: every lowering is enough, and none is not. -/
theorem above_size (σ : Equiv.Perm X) (t : ℝ) :
    (∃ h : X → ℝ, ∀ x, -t < h x - h (σ x)) ↔ 0 < t := by
  constructor
  · rintro ⟨h, hh⟩
    have h1 : ∑ _x : X, (-t) < ∑ x, (h x - h (σ x)) :=
      sum_lt_sum_of_nonempty univ_nonempty fun x _ => hh x
    rw [chain_zero, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    by_contra hn
    have := mul_nonneg h2.le (show 0 ≤ -t by linarith)
    linarith
  · intro h
    exact ⟨fun _ => 0, fun _ => by simpa using h⟩

end Size

end MissedContexts
