/-
  Propositions 1–4 of *Cycles and Twists*: a preference cycle placed
  in three value spaces (bounded line, circle, unbounded line), and the
  winding number. General statements, any length of cycle.
  Uses only core Lean, no Mathlib.

  Proposition 4 is stated in the note for three steps (`winding`, `lifts_iff`). For a closed
  walk of any length, with the steps given as a list, each in (−m/2, m/2) and adding up to
  w · m: a positive w needs more than 2w positive steps, a negative w more than −2w negative
  ones (`winding_list`, from `sum_le`, `sum_ge`); if all n steps are positive, 1 ≤ w and
  2w < n, and if all are negative, w ≤ −1 and −2w < n (`winding_cycle`); each such w occurs
  (`winding_attained`); the placement lifts exactly when w = 0 (`lifts_iff_list`). For n = 3
  this is Proposition 4; for four steps or more mixed signs no longer force w = 0
  (`mixed_four`: steps 4, 4, 4, −2 on a circle of circumference 10 wind once).
-/

module

@[expose] public section

namespace ValueSpaces

/-! ### Proposition 1: bounded line -/

/-- A model of a cycle on a bounded line has no compatible realisation.

  Alternatives form a type `A`; `prev a` is the alternative that beats `a`
  on the cycle. The context of the pair {prev a, a} is given by `S a`:
  `S a x y` means prev a may sit at value x while a sits at value y.
  Values are natural numbers bounded by `K`, which covers every finite chain.

  The proof uses only that every alternative has some alternative beating it.
  For a finite set of alternatives this is the same as containing a cycle;
  the theorem does not need finiteness of `A` or that `prev` closes up. -/
theorem bounded_line {A : Type} (prev : A → A) (S : A → Nat → Nat → Prop) (K : Nat)
    (realises : ∀ a x y, S a x y → y < x)
    (compatible : ∀ a x, (∃ y, S a x y) ↔ (∃ y', S (prev a) y' x))
    (nonempty : ∃ a x y, S a x y)
    (bounded : ∀ a x y, S a x y → x ≤ K ∧ y ≤ K) : False := by
  -- Climbing: for every k some alternative is allowed a value of at least k.
  have climb : ∀ k : Nat, ∃ a y, (∃ x, S a x y) ∧ k ≤ y := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, x, y, h⟩ := nonempty
      exact ⟨a, y, ⟨x, h⟩, Nat.zero_le y⟩
    | succ k ih =>
      obtain ⟨a, y, ⟨x, h⟩, hk⟩ := ih
      have hxy := realises a x y h
      obtain ⟨y', h'⟩ := (compatible a x).mp ⟨y, h⟩
      exact ⟨prev a, x, ⟨y', h'⟩, by omega⟩
  obtain ⟨a, y, ⟨x, h⟩, hk⟩ := climb (K + 1)
  have hb := (bounded a x y h).2
  omega

/-! ### Proposition 3: unbounded line -/

/-- The model on the integers: in the context of a pair with x ≻ y, every
    placement with x above y is allowed. -/
def lineModel (x y : Int) : Prop := y < x

/-- The model is compatible: in every context every alternative may take
    every value. -/
theorem lineModel_compatible :
    ∀ x : Int, (∃ y, lineModel x y) ↔ (∃ y', lineModel y' x) := by
  intro x
  constructor
  · intro _
    exact ⟨x + 1, show x < x + 1 by omega⟩
  · intro _
    exact ⟨x - 1, show x - 1 < x by omega⟩

/-- It has no global section: there is no placement a₀ > a₁ > … > aₙ > a₀
    of a cycle on the line. -/
theorem lineModel_no_global_section (n : Nat) (f : Nat → Int)
    (step : ∀ i, i < n → lineModel (f i) (f (i + 1)))
    (close : lineModel (f n) (f 0)) : False := by
  have down : ∀ k, k ≤ n → f k ≤ f 0 := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : f (k + 1) < f k := step k (by omega)
      omega
  have h3 := down n (Nat.le_refl n)
  have h4 : f 0 < f n := close
  omega

/-! ### Proposition 2: circle -/

/-- The circle with m points (ℤ/m): u is above v when u is less than half a
    turn ahead of v. -/
def Above (m u v : Nat) : Prop :=
  0 < (u + m - v) % m ∧ 2 * ((u + m - v) % m) < m

/-- A cycle of n ≥ 3 alternatives has a global section on the circle:
    place alternative i at n − 1 − i. Each step, including the closing step
    from the last alternative back to the first, is one notch. -/
theorem circle_section (n : Nat) (hn : 3 ≤ n) :
    (∀ i, i + 1 < n → Above n (n - 1 - i) (n - 1 - (i + 1))) ∧
    Above n (n - 1 - (n - 1)) (n - 1 - 0) := by
  constructor
  · intro i hi
    have e : n - 1 - i + n - (n - 1 - (i + 1)) = n + 1 := by omega
    unfold Above
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)]
    omega
  · have e : n - 1 - (n - 1) + n - (n - 1 - 0) = 1 := by omega
    unfold Above
    rw [e, Nat.mod_eq_of_lt (by omega : 1 < n)]
    omega

/-! ### Proposition 4: the winding number -/

/-- Three alternatives on a circle of circumference m. The steps of the closed
    walk a → b → c → a are d₁, d₂, d₃, each reduced to (−m/2, m/2) and nonzero
    (all pairs comparable); a positive step means the current alternative is
    above the next. Since the walk closes, d₁ + d₂ + d₃ = w · m.
    A cycle (all steps positive, or all negative) has w = ±1; a transitive
    tournament (mixed signs) has w = 0. -/
theorem winding (m d₁ d₂ d₃ w : Int) (hm : 0 < m)
    (b₁ : -m < 2 * d₁ ∧ 2 * d₁ < m) (b₂ : -m < 2 * d₂ ∧ 2 * d₂ < m)
    (b₃ : -m < 2 * d₃ ∧ 2 * d₃ < m)
    (closes : d₁ + d₂ + d₃ = w * m) :
    ((0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃) → w = 1) ∧
    ((d₁ < 0 ∧ d₂ < 0 ∧ d₃ < 0) → w = -1) ∧
    ((d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₃ ≠ 0) → ¬(0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃) →
      ¬(d₁ < 0 ∧ d₂ < 0 ∧ d₃ < 0) → w = 0) := by
  have hm' : (0 : Int) ≤ m := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro _
    by_cases h0 : w ≤ 0
    · have := Int.mul_le_mul_of_nonneg_right h0 hm'
      omega
    · by_cases h2 : 2 ≤ w
      · have := Int.mul_le_mul_of_nonneg_right h2 hm'
        omega
      · omega
  · intro _
    by_cases h0 : 0 ≤ w
    · have := Int.mul_le_mul_of_nonneg_right h0 hm'
      omega
    · by_cases h2 : w ≤ -2
      · have := Int.mul_le_mul_of_nonneg_right h2 hm'
        omega
      · omega
  · intro _ _ _
    by_cases h1 : 1 ≤ w
    · have := Int.mul_le_mul_of_nonneg_right h1 hm'
      omega
    · by_cases h2 : w ≤ -1
      · have := Int.mul_le_mul_of_nonneg_right h2 hm'
        omega
      · omega

/-- A placement on the circle lifts to the line (the steps close up there
    too) exactly when w = 0. -/
theorem lifts_iff (m d₁ d₂ d₃ w : Int) (hm : 0 < m)
    (closes : d₁ + d₂ + d₃ = w * m) :
    d₁ + d₂ + d₃ = 0 ↔ w = 0 := by
  have hm' : (0 : Int) ≤ m := by omega
  constructor
  · intro _
    by_cases h1 : 1 ≤ w
    · have := Int.mul_le_mul_of_nonneg_right h1 hm'
      omega
    · by_cases h2 : w ≤ -1
      · have := Int.mul_le_mul_of_nonneg_right h2 hm'
        omega
      · omega
  · intro h
    subst h
    rw [Int.zero_mul] at closes
    exact closes

/-! ### The winding number for a closed walk of any length -/

/-- The number of positive steps. -/
def npos : List Int → Int
  | [] => 0
  | d :: ds => (if 0 < d then 1 else 0) + npos ds

/-- The number of negative steps. -/
def nneg : List Int → Int
  | [] => 0
  | d :: ds => (if d < 0 then 1 else 0) + nneg ds

theorem npos_nonneg : ∀ ds : List Int, 0 ≤ npos ds
  | [] => by simp [npos]
  | d :: t => by
    have := npos_nonneg t
    rw [npos]; by_cases hp : 0 < d <;> simp only [hp, ↓reduceIte] <;> omega

theorem nneg_nonneg : ∀ ds : List Int, 0 ≤ nneg ds
  | [] => by simp [nneg]
  | d :: t => by
    have := nneg_nonneg t
    rw [nneg]; by_cases hp : d < 0 <;> simp only [hp, ↓reduceIte] <;> omega

/-- Steps below half the circumference add up to at most (m − 1)/2 for each positive one. -/
theorem sum_le (m : Int) : ∀ ds : List Int, (∀ d ∈ ds, 2 * d < m) →
    2 * ds.sum ≤ npos ds * (m - 1)
  | [], _ => by simp [npos]
  | d :: t, h => by
    have ih := sum_le m t (fun x hx => h x (List.mem_cons_of_mem d hx))
    have hd := h d (List.mem_cons_self ..)
    rw [List.sum_cons, npos, Int.add_mul]
    by_cases hp : 0 < d
    · simp only [hp, ↓reduceIte, Int.one_mul]; omega
    · simp only [hp, ↓reduceIte, Int.zero_mul]; omega

/-- … and at least −(m − 1)/2 for each negative one. -/
theorem sum_ge (m : Int) : ∀ ds : List Int, (∀ d ∈ ds, -m < 2 * d) →
    -(nneg ds * (m - 1)) ≤ 2 * ds.sum
  | [], _ => by simp [nneg]
  | d :: t, h => by
    have ih := sum_ge m t (fun x hx => h x (List.mem_cons_of_mem d hx))
    have hd := h d (List.mem_cons_self ..)
    rw [List.sum_cons, nneg, Int.add_mul]
    by_cases hp : d < 0
    · simp only [hp, ↓reduceIte, Int.one_mul]; omega
    · simp only [hp, ↓reduceIte, Int.zero_mul]; omega

/-- **Proposition 4 for a closed walk of any length.** The steps `ds` of a closed walk on a
    circle of circumference m, each reduced to (−m/2, m/2), add up to w · m. Then a positive
    winding number needs more than 2w positive steps, and a negative one more than −2w negative
    steps. -/
theorem winding_list (m w : Int) (hm : 0 < m) (ds : List Int)
    (hb : ∀ d ∈ ds, -m < 2 * d ∧ 2 * d < m) (closes : ds.sum = w * m) :
    (1 ≤ w → 2 * w < npos ds) ∧ (w ≤ -1 → -2 * w < nneg ds) := by
  have hm' : (0 : Int) ≤ m := by omega
  have h1 := sum_le m ds fun d hd => (hb d hd).2
  have h2 := sum_ge m ds fun d hd => (hb d hd).1
  have p0 := npos_nonneg ds
  have n0 := nneg_nonneg ds
  rw [closes] at h1 h2
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · apply Int.lt_of_not_ge
    intro hge
    have := Int.mul_le_mul_of_nonneg_right hge hm'
    have e : npos ds * (m - 1) = npos ds * m - npos ds := by rw [Int.mul_sub, Int.mul_one]
    have e2 : 2 * (w * m) = 2 * w * m := by rw [Int.mul_assoc]
    have := Int.mul_le_mul_of_nonneg_right hw hm'
    have hd0 : npos ds = 0 := by omega
    rw [hd0, Int.zero_mul] at h1
    omega
  · apply Int.lt_of_not_ge
    intro hge
    have := Int.mul_le_mul_of_nonneg_right hge hm'
    have e : nneg ds * (m - 1) = nneg ds * m - nneg ds := by rw [Int.mul_sub, Int.mul_one]
    have e2 : 2 * (w * m) = 2 * w * m := by rw [Int.mul_assoc]
    have e3 : -2 * w * m = -(2 * w * m) := by rw [Int.neg_mul, Int.neg_mul]
    have := Int.mul_le_mul_of_nonneg_right hw hm'
    have hd0 : nneg ds = 0 := by omega
    rw [hd0, Int.zero_mul] at h2
    omega

/-- A walk whose steps are all positive (a cycle run in its direction) has a winding number
    between 1 and (n − 1)/2 for n steps; all negative, between −(n − 1)/2 and −1. -/
theorem winding_cycle (m w : Int) (hm : 0 < m) (ds : List Int) (hne : ds ≠ [])
    (hb : ∀ d ∈ ds, -m < 2 * d ∧ 2 * d < m) (closes : ds.sum = w * m) :
    ((∀ d ∈ ds, 0 < d) → 1 ≤ w ∧ 2 * w < ds.length) ∧
    ((∀ d ∈ ds, d < 0) → w ≤ -1 ∧ -2 * w < ds.length) := by
  have hm' : (0 : Int) ≤ m := by omega
  have hw := winding_list m w hm ds hb closes
  have allpos : ∀ es : List Int, (∀ d ∈ es, 0 < d) → npos es = es.length ∧ 0 ≤ es.sum ∧
      (es ≠ [] → 0 < es.sum) := by
    intro es
    induction es with
    | nil => intro _; simp [npos]
    | cons d t ih =>
      intro h
      have := ih fun x hx => h x (List.mem_cons_of_mem d hx)
      have hd := h d (List.mem_cons_self ..)
      simp only [npos, hd, ↓reduceIte, List.length_cons, List.sum_cons]
      omega
  have allneg : ∀ es : List Int, (∀ d ∈ es, d < 0) → nneg es = es.length ∧ es.sum ≤ 0 ∧
      (es ≠ [] → es.sum < 0) := by
    intro es
    induction es with
    | nil => intro _; simp [nneg]
    | cons d t ih =>
      intro h
      have := ih fun x hx => h x (List.mem_cons_of_mem d hx)
      have hd := h d (List.mem_cons_self ..)
      simp only [nneg, hd, ↓reduceIte, List.length_cons, List.sum_cons]
      omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e1, -, e3⟩ := allpos ds h
    have hs := e3 hne
    have : 1 ≤ w := by
      apply Int.not_lt.mp; intro hlt
      have := Int.mul_le_mul_of_nonneg_right (show w ≤ 0 by omega) hm'
      rw [Int.zero_mul] at this; omega
    exact ⟨this, e1 ▸ hw.1 this⟩
  · obtain ⟨e1, -, e3⟩ := allneg ds h
    have hs := e3 hne
    have : w ≤ -1 := by
      apply Int.not_lt.mp; intro hlt
      have := Int.mul_le_mul_of_nonneg_right (show 0 ≤ w by omega) hm'
      rw [Int.zero_mul] at this; omega
    exact ⟨this, e1 ▸ hw.2 this⟩

/-- Every such winding number occurs: n steps of 2w on a circle of circumference 2n. -/
theorem winding_attained (n : Nat) (w : Int) (h1 : 1 ≤ w) (h2 : 2 * w < n) :
    let ds := List.replicate n (2 * w)
    (∀ d ∈ ds, -(2 * (n : Int)) < 2 * d ∧ 2 * d < 2 * n ∧ 0 < d) ∧ ds.sum = w * (2 * n) := by
  intro ds
  refine ⟨fun d hd => ?_, ?_⟩
  · have := List.eq_of_mem_replicate hd
    subst this; omega
  · show (List.replicate n (2 * w)).sum = w * (2 * n)
    have rep : ∀ k : Nat, (List.replicate k (2 * w)).sum = w * (2 * k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.sum_cons, ih]
        have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [this, Int.mul_add, Int.mul_add, Int.mul_one]
        omega
    exact rep n

/-- For n = 3 this gives Proposition 4: w ≠ 0 needs three steps of one sign. With four steps
    or more, mixed signs no longer force w = 0: on a circle of circumference 10 the steps
    4, 4, 4, −2 wind once. -/
theorem mixed_four : (4 : Int) + 4 + 4 + -2 = 1 * 10 ∧ (∀ d ∈ [(4 : Int), 4, 4, -2],
    -10 < 2 * d ∧ 2 * d < 10) := by
  refine ⟨by decide, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h <;> subst h <;> decide

/-- A placement lifts to the line (the steps close up there too) exactly when w = 0, for any
    number of steps. -/
theorem lifts_iff_list (m w : Int) (hm : 0 < m) (ds : List Int) (closes : ds.sum = w * m) :
    ds.sum = 0 ↔ w = 0 := by
  have hm' : (0 : Int) ≤ m := by omega
  constructor
  · intro h
    rw [closes] at h
    rcases Int.mul_eq_zero.mp h with h | h
    · exact h
    · omega
  · intro h; rw [closes, h, Int.zero_mul]

end ValueSpaces
