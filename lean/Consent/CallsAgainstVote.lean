module

public import Mathlib
public import Consent.PollFallback
public import Consent.Farkas

@[expose] public section

/-!
# Calling against a vote

The statements of *Calling against a Vote* (`notes/consent/calling-against-a-vote.md`). A proposal is
worth `y i` to voter `i`, and what is run after a call is worth `b i`. The proposal stands at the
threshold `k` when fewer than `k` voters prefer the fall-back (`PollFallback.runs` fails).

* `group_content` (Proposition 1): when a proposal stands, all but `k - 1` members of any group are
  at least as well off as under the fall-back.
* `price` (Proposition 2): the most a proposer can get from lotteries that content the voters in `T`
  is met by prices on their claims; the step from the optimum to the prices is Farkas' lemma.
* `compromise_iff` (Proposition 3): how much of a compromise a voter needs.
* `own_options` (Proposition 3): where every outsider cares for an option of their own, the vote's
  outcome keeps at most one less the share of the outsiders that have to be contented.
* `cycle_only`, `cycle_not_all`, `cycle_pair` (Proposition 4): three blocs in a majority cycle. Only
  the random ballot contents all three, no lottery is worse than it for all three, and a pair can
  improve on it at the cost of the third.
* `efficient_fallback` (Proposition 5): if a single voter can call and what follows a call is
  efficient, only proposals of the same worth to everyone stand.
* `silence_rests`, `silence_alone` (Proposition 6): if calling costs the caller, silence of all is
  at rest for `k ≥ 2`, and for `k = 1` exactly when nobody is short by more than the cost.
* `levels_add` (Proposition 7): over several levels the exceptions add up.
* `taken_in_steps` (Proposition 8): if each result is the next fall-back and `k ≥ 2`, one voter
  gets everything in steps none of which `k` voters find worse. `never_below`: not with `k = 1`.

Not here: the variant of Proposition 8 in which everyone who does not lose gains strictly.
-/

namespace CallsAgainstVote

open Finset PollFallback

variable {V : Type*} [Fintype V]

/-- The proposal `y` stands against the fall-back `b` at the threshold `k`. -/
def stands (y b : V → ℝ) (k : ℕ) : Prop := ¬ runs y b k

theorem stands_iff (y b : V → ℝ) (k : ℕ) : stands y b k ↔ (callers y b).card < k := not_le

/-- **Proposition 1.** In every group all but `k - 1` members are contented. -/
theorem group_content (y b : V → ℝ) (k : ℕ) (h : stands y b k) (G : Finset V) :
    G.card + 1 ≤ (G.filter fun i => b i ≤ y i).card + k := by
  classical
  have h1 := card_filter_add_card_filter_not (s := G) (fun i => b i ≤ y i)
  have h2 : (G.filter fun i => ¬ b i ≤ y i).card ≤ (callers y b).card := by
    refine card_le_card fun i hi => ?_
    simp only [mem_filter, not_le] at hi
    simp [callers, hi.2]
  have h3 := (stands_iff y b k).1 h
  omega

/-- **Proposition 2.** If no lottery that contents the voters `i : T` is worth more than `W` to the
proposer, there are prices `a` on their claims at which no single option is. -/
theorem price {X T : Type*} [Fintype X] [Fintype T] (u : T → X → ℝ) (e : T → ℝ) (U : X → ℝ)
    (W : ℝ) (h : ∀ L : X → ℝ, (∀ x, 0 ≤ L x) → ∑ x, L x = 1 →
      (∀ i, e i ≤ ∑ x, L x * u i x) → ∑ x, L x * U x ≤ W) :
    ∃ a : T → ℝ, 0 ≤ a ∧ ∀ x, U x + ∑ i, a i * (u i x - e i) ≤ W := by
  obtain ⟨a, ha, c, h1, h2⟩ := Farkas.lottery_dual u e (fun x => -U x) (-W) (by
    intro L h0 hs hc
    have := h L h0 hs hc
    simp only [mul_neg, sum_neg_distrib]
    linarith)
  refine ⟨a, ha, fun x => ?_⟩
  have := h1 x
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-- The easy half of Proposition 2: prices bound what the proposer can get. -/
theorem price_bound {X T : Type*} [Fintype X] [Fintype T] (u : T → X → ℝ) (e : T → ℝ) (U : X → ℝ)
    (W : ℝ) (a : T → ℝ) (ha : 0 ≤ a) (h : ∀ x, U x + ∑ i, a i * (u i x - e i) ≤ W)
    (L : X → ℝ) (h0 : ∀ x, 0 ≤ L x) (hs : ∑ x, L x = 1) (hc : ∀ i, e i ≤ ∑ x, L x * u i x) :
    ∑ x, L x * U x ≤ W := by
  have h1 : ∑ x, L x * (U x + ∑ i, a i * (u i x - e i)) ≤ ∑ x, L x * W :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (h0 x)
  have h2 : ∑ x, L x * ∑ i, a i * (u i x - e i) = ∑ i, a i * (∑ x, L x * u i x - e i) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have : e i = ∑ x, L x * e i := by rw [← sum_mul, hs, one_mul]
    conv_rhs => rw [this]
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have h3 : 0 ≤ ∑ i, a i * (∑ x, L x * u i x - e i) :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (sub_nonneg.2 (hc i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul] at h1
  linarith

/-- **Proposition 3.** A voter who is short by `d > 0` at the vote's outcome and ahead by `g ≥ 0`
at the compromise is contented exactly when the compromise has probability at least `d / (d + g)`. -/
theorem compromise_iff (d g l : ℝ) (hd : 0 < d) (hg : 0 ≤ g) :
    0 ≤ (1 - l) * (-d) + l * g ↔ d / (d + g) ≤ l := by
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Proposition 3, options of one's own.** `L none` is the probability of the vote's outcome and `L (some i)`
that of the option that only the outsider `i` cares for, who holds `s` under the fall-back. -/
theorem own_options (L : Option V → ℝ) (h0 : ∀ o, 0 ≤ L o) (hs : ∑ o, L o = 1) (s : ℝ)
    (hs0 : 0 ≤ s) (k : ℕ) (h : stands (fun i => L (some i)) (fun _ => s) k) :
    L none ≤ 1 - ((Fintype.card V : ℝ) + 1 - k) * s := by
  classical
  have h1 := group_content _ _ k h univ
  rw [Fintype.sum_option] at hs
  set C := univ.filter fun i : V => s ≤ L (some i)
  have h2 : (C.card : ℝ) * s ≤ ∑ i, L (some i) := by
    calc (C.card : ℝ) * s = ∑ _i ∈ C, s := by simp
      _ ≤ ∑ i ∈ C, L (some i) := sum_le_sum fun i hi => (mem_filter.1 hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h0 _
  have h3 : (Fintype.card V : ℝ) + 1 ≤ C.card + k := by
    rw [card_univ] at h1; exact_mod_cast h1
  nlinarith

/-- The sign argument behind Proposition 4. -/
lemma cycle_zero {A B C m n l : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) (hn : 0 ≤ n) (hn1 : n < 1)
    (hl : 0 ≤ l) (hl1 : l < 1) (h : A + B + C = 0) (h1 : 0 ≤ A + m * B) (h2 : 0 ≤ B + n * C)
    (h3 : 0 ≤ C + l * A) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have key : ∀ {A B C n l : ℝ}, 0 ≤ n → 0 ≤ l → l < 1 → A + B + C = 0 → 0 ≤ B + n * C →
      0 ≤ C + l * A → 0 ≤ C := by
    intro A B C n l hn hl hl1 h h2 h3
    by_contra hC
    push Not at hC
    have hB : 0 ≤ B := by nlinarith
    have hA : 0 < A := by
      by_contra hA; push Not at hA; nlinarith
    nlinarith
  have c := key hn hl hl1 h h2 h3
  have a := key hl hm hm1 (by linarith : B + C + A = 0) h3 h1
  have b := key hm hn hn1 (by linarith : C + A + B = 0) h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Proposition 4.** Blocs of shares `s` with the rankings abc, bca and cab and middle options worth
`m`, `n`, `l`: a lottery `y` that contents all three is the random ballot. -/
theorem cycle_only (s y : Fin 3 → ℝ) (m n l : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) (hn : 0 ≤ n)
    (hn1 : n < 1) (hl : 0 ≤ l) (hl1 : l < 1) (hs : s 0 + s 1 + s 2 = 1) (hy : y 0 + y 1 + y 2 = 1)
    (h1 : s 0 + m * s 1 ≤ y 0 + m * y 1) (h2 : s 1 + n * s 2 ≤ y 1 + n * y 2)
    (h3 : s 2 + l * s 0 ≤ y 2 + l * y 0) : y = s := by
  obtain ⟨a, b, c⟩ := cycle_zero (A := y 0 - s 0) (B := y 1 - s 1) (C := y 2 - s 2)
    hm hm1 hn hn1 hl hl1 (by linarith) (by linarith) (by linarith) (by linarith)
  funext i
  fin_cases i <;> simp <;> linarith

/-- No lottery is worse than the random ballot for all three blocs. -/
theorem cycle_not_all (s y : Fin 3 → ℝ) (m n l : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) (hn : 0 ≤ n)
    (hn1 : n < 1) (hl : 0 ≤ l) (hl1 : l < 1) (hs : s 0 + s 1 + s 2 = 1) (hy : y 0 + y 1 + y 2 = 1) :
    ¬ (y 0 + m * y 1 < s 0 + m * s 1 ∧ y 1 + n * y 2 < s 1 + n * s 2 ∧
      y 2 + l * y 0 < s 2 + l * s 0) := by
  rintro ⟨h1, h2, h3⟩
  have := cycle_only y s m n l hm hm1 hn hn1 hl hl1 hy hs h1.le h2.le h3.le
  subst this
  exact lt_irrefl _ h1

/-- Two of the blocs can do better than the random ballot, by moving weight to b. -/
theorem cycle_pair (s : Fin 3 → ℝ) (m n : ℝ) (hm : 0 < m)
    (hn1 : n < 1) (h0 : ∀ i, 0 < s i) (hs : s 0 + s 1 + s 2 = 1) :
    ∃ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1 ∧ s 0 + m * s 1 < y 0 + m * y 1 ∧
      s 1 + n * s 2 < y 1 + n * y 2 := by
  have h2 := h0 2
  have h1 := h0 1
  refine ⟨![s 0, s 1 + s 2, 0], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith [h0 0]
  · simp; linarith
  · simp; nlinarith
  · simp; nlinarith

omit [Fintype V] in
/-- **Proposition 5.** If the fall-back is efficient among the values `Y`, a proposal that nobody finds worse
is worth the same to everyone. -/
theorem efficient_fallback (Y : Set (V → ℝ)) (b : V → ℝ)
    (he : ∀ y ∈ Y, (∀ i, b i ≤ y i) → ∀ i, y i ≤ b i) (y : V → ℝ) (hy : y ∈ Y)
    (h : ∀ i, b i ≤ y i) : y = b := funext fun i => le_antisymm (he y hy h i) (h i)

/-- With threshold 1 a proposal stands exactly when nobody finds it worse. -/
theorem stands_one (y b : V → ℝ) : stands y b 1 ↔ ∀ i, b i ≤ y i := by
  rw [stands_iff, Nat.lt_one_iff, card_eq_zero]
  simp [callers, filter_eq_empty_iff]

/-- **Proposition 7.** Level `j + 1` stands against level `j` at the threshold `k j`. -/
theorem levels_add (y : ℕ → V → ℝ) (k : ℕ → ℕ) (h : ∀ j, stands (y (j + 1)) (y j) (k j)) (m : ℕ) :
    (callers (y m) (y 0)).card ≤ ∑ j ∈ range m, (k j - 1) := by
  classical
  induction m with
  | zero => simp [callers]
  | succ m ih =>
    have h1 := (stands_iff _ _ _).1 (h m)
    have h2 : callers (y (m + 1)) (y 0) ⊆ callers (y m) (y 0) ∪ callers (y (m + 1)) (y m) := by
      intro i hi
      simp only [callers, mem_filter, mem_univ, true_and, mem_union] at hi ⊢
      by_contra hc
      push Not at hc
      linarith
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [sum_range_succ]
    omega

/-- With threshold 1 at every level nobody ever falls below the first fall-back. -/
theorem never_below (y : ℕ → V → ℝ) (h : ∀ j, stands (y (j + 1)) (y j) 1) (m : ℕ) (i : V) :
    y 0 i ≤ y m i := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans ((stands_one _ _).1 (h m) i)

/-- **Proposition 8.** Shares of `n + 1` voters, voter 0 the one who takes. If each result is the next fall-back
and `k ≥ 2`, there is a course from equal shares to all for voter 0, of `m` steps for any
`m` with `n ≤ m * (k - 1)`, each of which stands. -/
theorem taken_in_steps (n k m : ℕ) (hk : 2 ≤ k) (hm : n ≤ m * (k - 1)) :
    ∃ y : ℕ → Fin (n + 1) → ℝ, (∀ i, y 0 i = 1 / (n + 1)) ∧ (∀ j i, 0 ≤ y j i) ∧
      (∀ j, ∑ i, y j i = 1) ∧ (∀ j, stands (y (j + 1)) (y j) k) ∧ y m 0 = 1 := by
  classical
  -- after `j` steps the voters `1, …, j (k - 1)` hold nothing
  let z : ℕ → Fin n → ℝ := fun j i => if (i : ℕ) < j * (k - 1) then 0 else 1 / (n + 1)
  have hp : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hz0 : ∀ j i, 0 ≤ z j i := fun j i => by simp only [z]; split_ifs <;> linarith
  have hz1 : ∀ j i, z j i ≤ 1 / (n + 1) := fun j i => by simp only [z]; split_ifs <;> linarith
  have hmono : ∀ j i, z (j + 1) i ≤ z j i := fun j i => by
    simp only [z]
    split_ifs with a b b
    · exact le_rfl
    · exact hp.le
    · exact absurd (lt_of_lt_of_le b (Nat.mul_le_mul_right _ (Nat.le_succ j))) a
    · exact le_rfl
  refine ⟨fun j => Fin.cons (1 - ∑ i, z j i) (z j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [z]; field_simp; ring
    · simp [z]
  · intro j i
    refine Fin.cases ?_ (fun i => ?_) i
    · have : ∑ i, z j i ≤ ∑ _i : Fin n, (1 / (n + 1) : ℝ) := sum_le_sum fun i _ => hz1 j i
      have h2 : ∑ _i : Fin n, (1 / (n + 1) : ℝ) = n / (n + 1) := by simp; ring
      have h3 : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      simp only [Fin.cons_zero]; linarith
    · simpa using hz0 j i
  · intro j; simp [Fin.sum_univ_succ]
  · intro j
    rw [stands_iff]
    have hsub : (callers (Fin.cons (1 - ∑ i, z (j + 1) i) (z (j + 1)) : Fin (n + 1) → ℝ)
        (Fin.cons (1 - ∑ i, z j i) (z j))).image Fin.val ⊆
        Finset.Ico (j * (k - 1) + 1) (j * (k - 1) + 1 + (k - 1)) := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      simp only [callers, mem_filter, mem_univ, true_and] at hi
      revert hi
      refine Fin.cases ?_ (fun i => ?_) i
      · intro hi
        have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hmono j i
        simp only [Fin.cons_zero] at hi; linarith
      · intro hi
        simp only [Fin.cons_succ, z] at hi
        simp only [Fin.val_succ, Finset.mem_Ico]
        have e : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
        split_ifs at hi with a b b
        · exact absurd hi (lt_irrefl _)
        · omega
        · linarith
        · exact absurd hi (lt_irrefl _)
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1
    exact lt_of_le_of_lt h1 (by omega)
  · have : ∀ i, z m i = 0 := fun i => by
      simp only [z]; rw [ite_eq_left (lt_of_lt_of_le i.2 hm)]
    simp [this]

/-- What voter `i` gets if `C` call and each caller pays `c`. -/
noncomputable def payoff [DecidableEq V] (k : ℕ) (y b : V → ℝ) (c : ℝ) (C : Finset V) (i : V) : ℝ :=
  value k (y i) (b i) C - if i ∈ C then c else 0

omit [Fintype V] in
/-- **Proposition 6.** With `k ≥ 2` nobody gains by being the only one to call. -/
theorem silence_rests [DecidableEq V] (k : ℕ) (hk : 2 ≤ k) (y b : V → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (i : V) : payoff k y b c {i} i ≤ payoff k y b c ∅ i := by
  have h1 : ¬ k ≤ 1 := by omega
  have h2 : k ≠ 0 := by omega
  simp [payoff, value, h1, h2, hc]

omit [Fintype V] in
/-- With `k = 1` the only caller gains exactly when short by more than the cost. -/
theorem silence_alone [DecidableEq V] (y b : V → ℝ) (c : ℝ) (i : V) :
    payoff 1 y b c {i} i ≤ payoff 1 y b c ∅ i ↔ b i - y i ≤ c := by
  simp only [payoff, value, card_singleton, le_refl, ite_true, mem_singleton, card_empty,
    notMem_empty, ite_false]
  norm_num
  constructor <;> intro h <;> linarith

end CallsAgainstVote
