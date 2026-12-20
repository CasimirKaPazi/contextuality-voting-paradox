/-
  The formula behind the tables on blocs of *When the Refusal of Takeover Is Forced*
  (`notes/alignment/refusing-takeover.md`, Sections 2 and 5) is the chance of the model.

  `BlocsTables.majNum a b k own` is computed from binomial numbers, and `Blocs.majority r c i` is the
  chance, over the sides of the two blocs and all votes, that voter i is on the winning side.

  * `majority_eq`: for blocs of a and b voters, a + b odd, and r = k/100 with k ≤ 100, the chance is
    `majNum a b k own / (4 · 200^(a + b))`, `own` telling in which bloc the voter is.

  The proof reads a list of numbers as a linear functional on functions of the number of votes (`val`),
  under which `row` is the sum of independent votes and `conv` the sum of two independent numbers
  (`E_count`, `val_conv`).
-/
module

public import Mathlib
public import Alignment.Blocs
public import Alignment.BlocsTables

@[expose] public section

open Finset

namespace BlocsFormula

open Blocs BlocsTables

/-! ### Lists as functionals -/

/-- Σ_j l_j f(j). -/
def val : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | x :: xs, f => x * f 0 + val xs fun j => f (j + 1)

lemma val_addL : ∀ (xs ys : List ℕ) (f : ℕ → ℝ), val (addL xs ys) f = val xs f + val ys f
  | [], ys, f => by simp [addL, val]
  | x :: xs, [], f => by simp [addL, val]
  | x :: xs, y :: ys, f => by
    simp only [addL, val, val_addL xs ys]
    push_cast; ring

lemma val_map_mul (c : ℕ) : ∀ (xs : List ℕ) (f : ℕ → ℝ), val (xs.map (· * c)) f = c * val xs f
  | [], f => by simp [val]
  | x :: xs, f => by
    simp only [List.map_cons, val, val_map_mul c xs]
    push_cast; ring

lemma val_mul_map (c : ℕ) : ∀ (xs : List ℕ) (f : ℕ → ℝ), val (xs.map (c * ·)) f = c * val xs f
  | [], f => by simp [val]
  | x :: xs, f => by
    simp only [List.map_cons, val, val_mul_map c xs]
    push_cast; ring

lemma val_conv : ∀ (xs ys : List ℕ) (f : ℕ → ℝ),
    val (conv xs ys) f = val xs fun i => val ys fun j => f (i + j)
  | [], ys, f => by simp [conv, val]
  | x :: xs, ys, f => by
    simp only [conv, val_addL, val_mul_map, val, val_conv xs ys]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    congr 2
    funext i
    congr 1
    funext j
    congr 1; omega

lemma val_sum : ∀ l : List ℕ, ((l.sum : ℕ) : ℝ) = val l fun _ => 1
  | [] => by simp [val]
  | x :: xs => by simp only [List.sum_cons, val, ← val_sum xs]; push_cast; ring

lemma val_zero : ∀ l : List ℕ, val l (fun _ => 0) = 0
  | [] => rfl
  | x :: xs => by simp only [val, val_zero xs]; ring

lemma val_drop : ∀ (n : ℕ) (l : List ℕ),
    (((l.drop n).sum : ℕ) : ℝ) = val l fun j => if n ≤ j then 1 else 0
  | 0, l => by rw [List.drop_zero, val_sum]; simp
  | n + 1, [] => by simp [val]
  | n + 1, x :: xs => by
    simp only [List.drop_succ_cons, val, val_drop n xs, Nat.add_le_add_iff_right]
    simp

lemma val_take : ∀ (n : ℕ) (l : List ℕ),
    (((l.take n).sum : ℕ) : ℝ) = val l fun j => if j < n then 1 else 0
  | 0, l => by simp [val_zero]
  | n + 1, [] => by simp [val]
  | n + 1, x :: xs => by
    simp only [List.take_succ_cons, List.sum_cons, val, Nat.add_lt_add_iff_right]
    rw [Nat.cast_add, val_take n xs]
    simp

/-! ### Independent votes -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The votes with the vote of v turned round. -/
def flip (v : V) (σ : V → Bool) : V → Bool := Function.update σ v (!σ v)

omit [Fintype V] in
lemma flip_flip (v : V) : Function.Involutive (flip v) := fun σ => by
  funext u
  by_cases h : u = v
  · subst h; simp [flip]
  · simp [flip, h]

/-- The vote of v is independent of what does not depend on it. -/
lemma E_vote (m : V → ℝ) (v : V) {g h : (V → Bool) → ℝ} (hg : ∀ σ, g (flip v σ) = g σ)
    (hh : ∀ σ, h (flip v σ) = h σ) :
    E m (fun σ => if σ v then g σ else h σ) = (1 + m v) / 2 * E m g + (1 - m v) / 2 * E m h := by
  -- the weight of the other votes
  let W : (V → Bool) → ℝ := fun σ => ∏ u ∈ univ.erase v, (1 + sg (σ u) * m u) / 2
  have hw : ∀ σ, w m σ = (1 + sg (σ v) * m v) / 2 * W σ := fun σ =>
    (mul_prod_erase univ (fun u => (1 + sg (σ u) * m u) / 2) (mem_univ v)).symm
  have hW : ∀ σ, W (flip v σ) = W σ := fun σ => prod_congr rfl fun u hu => by
    simp [flip, ne_of_mem_erase hu]
  have hfv : ∀ σ : V → Bool, flip v σ v = !σ v := fun σ => by simp [flip]
  have hsum : ∀ F : (V → Bool) → ℝ, ∑ σ, F σ = (∑ σ, (F σ + F (flip v σ))) / 2 := fun F => by
    have := Equiv.sum_comp (flip_flip v).toPerm F
    simp only [Function.Involutive.coe_toPerm] at this
    rw [sum_add_distrib, this]; ring
  have hE : ∀ f : (V → Bool) → ℝ, (∀ σ, f (flip v σ) = f σ) → E m f = (∑ σ, W σ * f σ) / 2 :=
    fun f hf => by
      unfold E
      rw [hsum]
      congr 1
      refine sum_congr rfl fun σ _ => ?_
      rw [hw, hw, hW, hf, hfv, sg_not]; ring
  rw [hE g hg, hE h hh]
  unfold E
  rw [hsum, mul_div_assoc', mul_div_assoc', ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  beta_reduce
  rw [hw, hw, hW, hg, hh, hfv]
  cases σ v <;> simp <;> ring

/-- The number of votes for the first side in A. -/
def cnt (A : Finset V) (σ : V → Bool) : ℕ := (A.filter fun u => σ u = true).card

omit [Fintype V] in
lemma cnt_flip {A : Finset V} {v : V} (h : v ∉ A) (σ : V → Bool) : cnt A (flip v σ) = cnt A σ := by
  unfold cnt
  congr 1
  refine filter_congr fun u hu => ?_
  have : u ≠ v := fun e => h (e ▸ hu)
  simp [flip, this]

omit [Fintype V] in
lemma cnt_insert {A : Finset V} {v : V} (h : v ∉ A) (σ : V → Bool) :
    cnt (insert v A) σ = (if σ v then 1 else 0) + cnt A σ := by
  unfold cnt
  rw [filter_insert]
  split_ifs with hv
  · rw [card_insert_of_notMem fun hm => h (mem_filter.1 hm).1, add_comm]
  · rw [zero_add]

/-- The votes of A, each for the first side with the probability x/200, beside what does not depend
    on them. -/
lemma E_count {x : ℕ} (hx : x ≤ 200) (m : V → ℝ) (A B : Finset V) (hAB : Disjoint A B)
    (hm : ∀ v ∈ A, (1 + m v) / 2 = x / 200) (f : ℕ → ℝ) :
    200 ^ A.card * E m (fun σ => f (cnt A σ + cnt B σ)) =
      val (row x A.card) fun i => E m fun σ => f (i + cnt B σ) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [cnt, row, val]
  | insert v A hv ih =>
    rw [disjoint_insert_left] at hAB
    have hm' : ∀ u ∈ A, (1 + m u) / 2 = x / 200 := fun u hu => hm u (mem_insert_of_mem hu)
    have h1 := hm v (mem_insert_self v A)
    have h2 : (1 - m v) / 2 = ((200 - x : ℕ) : ℝ) / 200 := by
      rw [Nat.cast_sub hx]; push_cast; linarith
    have e : E m (fun σ => f (cnt (insert v A) σ + cnt B σ)) =
        E m (fun σ => if σ v then f (cnt A σ + cnt B σ + 1) else f (cnt A σ + cnt B σ)) := by
      unfold E
      refine sum_congr rfl fun σ _ => ?_
      beta_reduce
      rw [cnt_insert hv]
      split_ifs
      · congr 2; omega
      · rw [zero_add]
    have hfl : ∀ σ, cnt A (flip v σ) + cnt B (flip v σ) = cnt A σ + cnt B σ := fun σ => by
      rw [cnt_flip hv, cnt_flip hAB.1]
    rw [e, E_vote m v (fun σ => by rw [hfl]) (fun σ => by rw [hfl]), h1, h2, card_insert_of_notMem hv]
    have i1 := ih hAB.2 hm' fun j => f (j + 1)
    have i2 := ih hAB.2 hm' f
    simp only [row, val_addL, val, val_map_mul, Nat.cast_zero, zero_mul, zero_add]
    have e3 : (fun j => E m fun σ => f (j + 1 + cnt B σ)) =
        fun j => E m fun σ => f (j + cnt B σ + 1) := by
      funext j; unfold E
      refine sum_congr rfl fun σ _ => ?_
      beta_reduce
      rw [show j + 1 + cnt B σ = j + cnt B σ + 1 by omega]
    rw [e3, ← i1, ← i2, pow_succ]
    ring

/-- The distribution of the votes of two blocs. -/
lemma E_two {x y : ℕ} (hx : x ≤ 200) (hy : y ≤ 200) (m : V → ℝ) {A B : Finset V}
    (hAB : Disjoint A B) (hA : ∀ v ∈ A, (1 + m v) / 2 = x / 200)
    (hB : ∀ v ∈ B, (1 + m v) / 2 = y / 200) (f : ℕ → ℝ) :
    200 ^ (A.card + B.card) * E m (fun σ => f (cnt A σ + cnt B σ)) =
      val (conv (row x A.card) (row y B.card)) f := by
  have h1 := E_count hx m A B hAB hA f
  have h2 : ∀ i, 200 ^ B.card * E m (fun σ => f (i + cnt B σ)) =
      val (row y B.card) fun j => f (i + j) := fun i => by
    have h := E_count hy m B ∅ (disjoint_empty_right B) hB fun j => f (i + j)
    simpa [cnt, E_one, E_mul, show ∀ a : ℝ, E m (fun _ => a) = a from fun a => by
      have := E_mul m a fun _ => 1
      simpa [E_one] using this] using h
  have h3 : ∀ (l : List ℕ) (c : ℝ) (g : ℕ → ℝ), c * val l g = val l fun i => c * g i := by
    intro l
    induction l with
    | nil => intro c g; simp [val]
    | cons z zs ih => intro c g; simp only [val, mul_add, ih]; ring
  rw [val_conv, pow_add, mul_comm ((200 : ℝ) ^ A.card), mul_assoc, h1, h3]
  simp only [h2]

/-! ### The chance of being on the winning side -/

omit [DecidableEq V] in
/-- The sum of the votes, by their number. -/
lemma S_cnt (σ : V → Bool) : S σ = 2 * (cnt univ σ : ℝ) - Fintype.card V := by
  unfold S cnt
  have h : ∀ v, sg (σ v) = 2 * (if σ v = true then (1 : ℝ) else 0) - 1 := fun v => by
    cases σ v <;> norm_num [sg]
  rw [sum_congr rfl fun v _ => h v, sum_sub_distrib, ← mul_sum, card_filter]
  simp

/-- With the sides fixed, the chance that i is on the winning side. -/
lemma E_wins {x y : ℕ} (hx : x ≤ 200) (hy : y ≤ 200) (m : V → ℝ) {A B : Finset V} {i : V}
    {a b n : ℕ} (hAB : Disjoint A B) (hcov : univ.erase i = A ∪ B) (hA : ∀ v ∈ A, (1 + m v) / 2 = x / 200)
    (hB : ∀ v ∈ B, (1 + m v) / 2 = y / 200) {z : ℕ} (hz : z ≤ 200) (hi : (1 + m i) / 2 = z / 200)
    (ha : A.card = a) (hb : B.card = b) (hn : a + b = 2 * n) :
    200 ^ (a + b + 1) * E m (fun σ => if σ i = maj σ then 1 else 0) =
      (z * ((conv (row x a) (row y b)).drop n).sum +
        (200 - z) * ((conv (row x a) (row y b)).take (n + 1)).sum : ℕ) := by
  subst ha hb
  have hiA : i ∉ A := fun h => by
    have : i ∈ univ.erase i := hcov ▸ mem_union_left B h
    exact absurd this (notMem_erase i _)
  have hiB : i ∉ B := fun h => by
    have : i ∈ univ.erase i := hcov ▸ mem_union_right A h
    exact absurd this (notMem_erase i _)
  have huniv : (univ : Finset V) = insert i (A ∪ B) := by rw [← hcov, insert_erase (mem_univ i)]
  have hcard : Fintype.card V = 2 * n + 1 := by
    rw [← card_univ, huniv, card_insert_of_notMem (by simp [hiA, hiB]), card_union_of_disjoint hAB, hn]
  have hcU : ∀ σ, cnt (A ∪ B) σ = cnt A σ + cnt B σ := fun σ => by
    unfold cnt
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hAB)]
  have hmaj : ∀ σ : V → Bool, maj σ = decide (n + 1 ≤ cnt univ σ) := fun σ => by
    unfold maj
    rw [S_cnt, hcard]
    refine decide_eq_decide.2 ?_
    rw [sub_pos]
    constructor
    · intro h
      have : 2 * n + 1 < 2 * cnt univ σ := by exact_mod_cast h
      omega
    · intro h
      exact_mod_cast (by omega : 2 * n + 1 < 2 * cnt univ σ)
  have e : E m (fun σ => if σ i = maj σ then (1 : ℝ) else 0) =
      E m (fun σ => if σ i then (if n ≤ cnt A σ + cnt B σ then 1 else 0) else
        if cnt A σ + cnt B σ < n + 1 then 1 else 0) := by
    unfold E
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    have hc : cnt univ σ = (if σ i then 1 else 0) + (cnt A σ + cnt B σ) := by
      rw [huniv, cnt_insert (by simp [hiA, hiB]), hcU]
    beta_reduce
    rw [hmaj, hc]
    cases σ i
    · simp only [Bool.false_eq_true, ite_false, zero_add]
      by_cases h : n + 1 ≤ cnt A σ + cnt B σ
      · simp [h, not_lt.2 h]
      · simp [h, not_le.1 h]
    · simp only [ite_true]
      by_cases h : n ≤ cnt A σ + cnt B σ
      · simp [h, show n + 1 ≤ 1 + (cnt A σ + cnt B σ) by omega]
      · simp [h, show ¬n + 1 ≤ 1 + (cnt A σ + cnt B σ) by omega]
  have hfl : ∀ σ, cnt A (flip i σ) + cnt B (flip i σ) = cnt A σ + cnt B σ := fun σ => by
    rw [cnt_flip hiA, cnt_flip hiB]
  have h1 := E_two hx hy m hAB hA hB fun j => if n ≤ j then 1 else 0
  have h2 := E_two hx hy m hAB hA hB fun j => if j < n + 1 then 1 else 0
  have h3 : (1 - m i) / 2 = ((200 - z : ℕ) : ℝ) / 200 := by
    rw [Nat.cast_sub hz]; push_cast; linarith
  rw [e, E_vote m i (fun σ => by rw [hfl]) (fun σ => by rw [hfl]), hi, h3]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, val_drop, val_take, ← h1, ← h2, pow_succ]
  ring

/-- **The formula is the chance**, for blocs of any sizes a and b with a + b odd. -/
theorem majority_eq {a b k : ℕ} (hk : k ≤ 100) (hodd : Odd (a + b)) (c : V → Bool)
    (ha : (univ.filter fun v => c v = true).card = a)
    (hb : (univ.filter fun v => c v = false).card = b) (i : V) :
    majority ((k : ℝ) / 100) c i = (majNum a b k (c i) : ℝ) / (4 * 200 ^ (a + b)) := by
  obtain ⟨n, hn⟩ := hodd
  -- the probability of a vote for the first side in a bloc whose side is q
  let pr : Bool → ℕ := fun q => if q then 100 + k else 100 - k
  have hpr : ∀ q, pr q ≤ 200 := fun q => by cases q <;> simp [pr] <;> omega
  have hmean : ∀ q, (1 + (k : ℝ) / 100 * sg q) / 2 = (pr q : ℝ) / 200 := fun q => by
    cases q
    · simp only [pr, sg_false, Bool.false_eq_true, ite_false]
      rw [Nat.cast_sub hk]; push_cast; ring
    · simp only [pr, sg_true, ite_true]; push_cast; ring
  have hcase : ∀ x y : Bool, 200 ^ (a + b) * E (fun v => (k : ℝ) / 100 * sg (if c v then x else y))
      (fun σ => if σ i = maj σ then 1 else 0) = (case a b (c i) (pr x) (pr y) : ℕ) := by
    intro x y
    have hAB : Disjoint ((univ.filter fun v => c v = true).erase i)
        ((univ.filter fun v => c v = false).erase i) := by
      refine disjoint_left.2 fun v h1 h2 => ?_
      have e1 := (mem_filter.1 (mem_of_mem_erase h1)).2
      have e2 := (mem_filter.1 (mem_of_mem_erase h2)).2
      rw [e1] at e2; cases e2
    have hcov : univ.erase i = (univ.filter fun v => c v = true).erase i ∪
        (univ.filter fun v => c v = false).erase i := by
      ext v; cases h : c v <;> simp [h]
    have hA : ∀ v ∈ (univ.filter fun v => c v = true).erase i,
        (1 + (k : ℝ) / 100 * sg (if c v then x else y)) / 2 = (pr x : ℝ) / 200 := fun v hv => by
      rw [(mem_filter.1 (mem_of_mem_erase hv)).2]; exact hmean x
    have hB : ∀ v ∈ (univ.filter fun v => c v = false).erase i,
        (1 + (k : ℝ) / 100 * sg (if c v then x else y)) / 2 = (pr y : ℝ) / 200 := fun v hv => by
      rw [(mem_filter.1 (mem_of_mem_erase hv)).2]; exact hmean y
    have hneed : (a + b - 1) / 2 = n := by omega
    have hneed' : a + b - n = n + 1 := by omega
    cases hci : c i
    · have hmem : i ∈ univ.filter fun v => c v = false := by simp [hci]
      have hnot : i ∉ univ.filter fun v => c v = true := by simp [hci]
      have hb1 : 0 < b := hb ▸ card_pos.2 ⟨i, hmem⟩
      have h := E_wins (hpr x) (hpr y) (fun v => (k : ℝ) / 100 * sg (if c v then x else y)) hAB hcov
        hA hB (hpr y) (i := i) (by simp only [hci]; exact hmean y) (a := a) (b := b - 1) (n := n)
        (by rw [erase_eq_of_notMem hnot, ha]) (by rw [card_erase_of_mem hmem, hb]) (by omega)
      rw [show a + (b - 1) + 1 = a + b by omega] at h
      rw [h]
      simp only [case, hneed, hneed', Bool.false_eq_true, ite_false]
    · have hmem : i ∈ univ.filter fun v => c v = true := by simp [hci]
      have hnot : i ∉ univ.filter fun v => c v = false := by simp [hci]
      have ha1 : 0 < a := ha ▸ card_pos.2 ⟨i, hmem⟩
      have h := E_wins (hpr x) (hpr y) (fun v => (k : ℝ) / 100 * sg (if c v then x else y)) hAB hcov
        hA hB (hpr x) (i := i) (by simp only [hci]; exact hmean x) (a := a - 1) (b := b) (n := n)
        (by rw [card_erase_of_mem hmem, ha]) (by rw [erase_eq_of_notMem hnot, hb]) (by omega)
      rw [show a - 1 + b + 1 = a + b by omega] at h
      rw [h]
      simp only [case, hneed, hneed', ite_true]
  have hp : (0 : ℝ) < 200 ^ (a + b) := by positivity
  rw [eq_div_iff (by positivity), majority, T, sum_sides]
  simp only [Fintype.sum_bool]
  have h1 := hcase true true
  have h2 := hcase true false
  have h3 := hcase false true
  have h4 := hcase false false
  simp only [pr, Bool.false_eq_true, ite_true, ite_false] at h1 h2 h3 h4
  unfold majNum
  push_cast
  rw [← h1, ← h2, ← h3, ← h4]
  simp only [Bool.ite_true_right, Bool.ite_false_right]
  ring

end BlocsFormula
