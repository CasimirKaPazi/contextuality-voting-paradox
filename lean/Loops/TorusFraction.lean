/-
  The noncontextual fraction where every step is a one-to-one map: *Flat Squares: What a Product of Loops Keeps*
  (`notes/loops/flat-squares.md`, Section 4, Proposition 4 (d)).

  A system has finitely many places W, and every step c carries the values at `src c` to those at `tgt c` by a
  one-to-one map σ c. A model gives a lottery π w at every place that the steps carry along, with the weight of a at
  the pair (a, σ c a) of the step c. A weighting of the global assignments is below the model (`Below`) if its
  weight on every pair of values of every step is at most that of the model; the largest total weight is the
  noncontextual fraction.

  * `fraction`: if the places are connected, the fraction is the weight under π at the root of the values from
    which a section starts.
  * `torus_section`: on a product of two loops with flat squares, a section starts from x exactly when the products
    m and n of the maps around the two loops through the root both leave x in place.
  * `torus_fraction`: so the fraction of the product is the weight f of the common fixed values, and
    `loop_fraction`: that of one loop is the weight of the fixed values of its map.
  * `torus_bounds`: f₁ + f₂ − 1 ≤ f ≤ min(f₁, f₂).
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace TorusFraction

/-! ### Any connected system of one-to-one maps -/

section System

variable {W V C : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  (src tgt : C → W) (σ : C → Equiv.Perm V)

/-- A section: values at all places that every step carries along. -/
def IsSection (g : W → V) : Prop := ∀ c, g (tgt c) = σ c (g (src c))

/-- A model: lotteries at the places that every step carries along. -/
def IsModel (π : W → V → ℝ) : Prop :=
  (∀ w, (∀ a, 0 ≤ π w a) ∧ ∑ a, π w a = 1) ∧ ∀ c a, π (tgt c) (σ c a) = π (src c) a

/-- A weighting of the assignments that is below the model on every step. -/
def Below (π : W → V → ℝ) (ν : (W → V) → ℝ) : Prop :=
  (∀ g, 0 ≤ ν g) ∧ ∀ c a b, (∑ g, if g (src c) = a ∧ g (tgt c) = b then ν g else 0) ≤
    if b = σ c a then π (src c) a else 0

/-- Two places joined by a step. -/
def Adj (u v : W) : Prop := ∃ c, (src c = u ∧ tgt c = v) ∨ (src c = v ∧ tgt c = u)

variable {src tgt σ}

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
/-- Along a section the model has the same weight everywhere, and two sections that agree at one place agree. -/
lemma along {o : W} (hcon : ∀ w, Relation.ReflTransGen (Adj src tgt) o w) {g : W → V}
    (hg : IsSection src tgt σ g) :
    (∀ π : W → V → ℝ, (∀ c a, π (tgt c) (σ c a) = π (src c) a) → ∀ w, π w (g w) = π o (g o)) ∧
      ∀ g', IsSection src tgt σ g' → g' o = g o → g' = g := by
  refine ⟨fun π hπ w => ?_, fun g' hg' h0 => funext fun w => ?_⟩
  · induction hcon w with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · rw [hg c, hπ, ih]
      · rw [← hπ c, ← hg c, ih]
  · induction hcon w with
    | refl => exact h0
    | tail _ h ih =>
      obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · rw [hg c, hg' c, ih]
      · rw [hg c, hg' c] at ih; exact (σ c).injective ih

open Classical in
/-- **The fraction of a connected system** is the weight of the values from which a section starts. -/
theorem fraction {π : W → V → ℝ} (hπ : IsModel src tgt σ π) {o : W}
    (hcon : ∀ w, Relation.ReflTransGen (Adj src tgt) o w) (ho : ∃ c, src c = o) :
    IsGreatest {m | ∃ ν, Below src tgt σ π ν ∧ ∑ g, ν g = m}
      (∑ x, if ∃ g, IsSection src tgt σ g ∧ g o = x then π o x else 0) := by
  constructor
  · let ν : (W → V) → ℝ := fun g => if IsSection src tgt σ g then π o (g o) else 0
    refine ⟨ν, ⟨fun g => ?_, fun c a b => ?_⟩, ?_⟩
    · simp only [ν]; split_ifs; exacts [(hπ.1 o).1 _, le_rfl]
    · -- at most one section has the value a at the start of the step
      have hR : (0 : ℝ) ≤ if b = σ c a then π (src c) a else 0 := by
        split_ifs; exacts [(hπ.1 _).1 _, le_rfl]
      by_cases hex : ∃ g, IsSection src tgt σ g ∧ g (src c) = a ∧ g (tgt c) = b
      · obtain ⟨g, hg, h1, h2⟩ := hex
        rw [sum_eq_single g]
        · have hb : b = σ c a := by rw [← h2, hg c, h1]
          simp only [ν, h1, h2, hg, and_self, ite_true]
          rw [ite_eq_left hb, ← h1]
          exact ((along hcon hg).1 π hπ.2 (src c)).ge
        · intro g' _ hne
          simp only [ν]
          split_ifs with h3 h4
          · refine absurd ?_ hne
            -- from the start of c back to the root the values agree as well
            have back : ∀ w, Relation.ReflTransGen (Adj src tgt) (src c) w := fun w => by
              have rev : ∀ u, Relation.ReflTransGen (Adj src tgt) o u →
                  Relation.ReflTransGen (Adj src tgt) u o := fun u hu => by
                induction hu with
                | refl => exact .refl
                | tail _ h ih => exact .head (let ⟨d, hd⟩ := h; ⟨d, hd.symm⟩) ih
              exact (rev _ (hcon (src c))).trans (hcon w)
            exact (along back hg).2 g' h4 (h3.1.trans h1.symm)
          · rfl
          · rfl
        · intro h; exact absurd (mem_univ g) h
      · refine le_trans (le_of_eq (sum_eq_zero fun g _ => ?_)) hR
        simp only [ν]
        split_ifs with h3 h4
        · exact absurd ⟨g, h4, h3⟩ hex
        · rfl
        · rfl
    · -- the sections are numbered by their value at the root
      have e : ∀ g, ν g = ∑ x, if g o = x then (if IsSection src tgt σ g then π o x else 0) else 0 :=
        fun g => by simp [ν]
      simp only [e]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases hex : ∃ g, IsSection src tgt σ g ∧ g o = x
      · obtain ⟨g, hg, h1⟩ := hex
        rw [ite_eq_left ⟨g, hg, h1⟩, sum_eq_single g]
        · simp [h1, hg]
        · intro g' _ hne
          split_ifs with h3 h4
          · exact absurd ((along hcon hg).2 g' h4 (h3.trans h1.symm)) hne
          · rfl
          · rfl
        · intro h; exact absurd (mem_univ g) h
      · rw [ite_eq_right hex]
        refine sum_eq_zero fun g _ => ?_
        split_ifs with h3 h4
        · exact absurd ⟨g, h4, h3⟩ hex
        · rfl
        · rfl
  · rintro _ ⟨ν, ⟨hν0, hν⟩, rfl⟩
    -- only sections have weight
    have supp : ∀ g, ¬ IsSection src tgt σ g → ν g = 0 := fun g hg => by
      unfold IsSection at hg
      push Not at hg
      obtain ⟨c, hc⟩ := hg
      have h1 := hν c (g (src c)) (g (tgt c))
      rw [ite_eq_right hc] at h1
      have h2 := single_le_sum (f := fun g' => if g' (src c) = g (src c) ∧ g' (tgt c) = g (tgt c) then ν g' else 0)
        (fun g' _ => by split_ifs; exacts [hν0 g', le_rfl]) (mem_univ g)
      simp only [and_self, ite_true] at h2
      exact le_antisymm (h2.trans h1) (hν0 g)
    obtain ⟨c, rfl⟩ := ho
    have e : ∑ g, ν g = ∑ x, ∑ g, if g (src c) = x then ν g else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun g _ => by simp
    rw [e]
    refine sum_le_sum fun x _ => ?_
    split_ifs with hex
    · calc ∑ g, (if g (src c) = x then ν g else 0)
          = ∑ b, ∑ g, if g (src c) = x ∧ g (tgt c) = b then ν g else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun g _ => ?_
            by_cases h : g (src c) = x <;> simp [h]
        _ ≤ ∑ b, if b = σ c x then π (src c) x else 0 := sum_le_sum fun b _ => hν c x b
        _ = π (src c) x := by simp
    · refine le_of_eq (sum_eq_zero fun g _ => ?_)
      split_ifs with h
      · exact supp g fun hg => hex ⟨g, hg, h⟩
      · rfl

end System

/-! ### One loop -/

section Loop

variable {V : Type*}

/-- The value after i steps from x. -/
def run (τ : ℕ → Equiv.Perm V) (x : V) : ℕ → V
  | 0 => x
  | i + 1 => τ i (run τ x i)

lemma run_period {p : ℕ} {τ : ℕ → Equiv.Perm V} (hτ : ∀ i, τ (i + p) = τ i) {x : V} (hx : run τ x p = x)
    (i : ℕ) : run τ x (i + p) = run τ x i := by
  induction i with
  | zero => rw [Nat.zero_add]; exact hx
  | succ i ih =>
    rw [Nat.add_right_comm]
    change τ (i + p) (run τ x (i + p)) = τ i (run τ x i)
    rw [hτ, ih]

lemma run_mod {p : ℕ} {τ : ℕ → Equiv.Perm V} (hτ : ∀ i, τ (i + p) = τ i) {x : V} (hx : run τ x p = x)
    (i : ℕ) : run τ x (i % p) = run τ x i := by
  conv_rhs => rw [← Nat.mod_add_div i p]
  induction i / p with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, run_period hτ hx, ih]

variable {p : ℕ} [NeZero p]

lemma val_succ (i : ZMod p) : (i + 1).val = (i.val + 1) % p := by
  rw [← ZMod.val_natCast]; simp

/-- The steps of a loop with p places, counted by the natural numbers. -/
def unroll (σ : ZMod p → Equiv.Perm V) (i : ℕ) : Equiv.Perm V := σ i

omit [NeZero p] in
lemma unroll_period (σ : ZMod p → Equiv.Perm V) (i : ℕ) : unroll σ (i + p) = unroll σ i := by
  unfold unroll; simp

/-- A section of a loop starts from the values that the map around the loop leaves in place. -/
lemma loop_section (σ : ZMod p → Equiv.Perm V) (x : V) :
    (∃ g : ZMod p → V, (∀ i, g (i + 1) = σ i (g i)) ∧ g 0 = x) ↔ run (unroll σ) x p = x := by
  constructor
  · rintro ⟨g, hg, h0⟩
    have : ∀ i : ℕ, g i = run (unroll σ) x i := fun i => by
      induction i with
      | zero => simpa [run] using h0
      | succ i ih => rw [Nat.cast_succ, hg, ih]; rfl
    rw [← this p]; simpa using h0
  · intro hx
    refine ⟨fun i => run (unroll σ) x i.val, fun i => ?_, by simp [run]⟩
    dsimp only
    rw [val_succ, run_mod (unroll_period σ) hx]
    change unroll σ i.val _ = _
    unfold unroll
    rw [ZMod.natCast_zmod_val]

variable [Fintype V] [DecidableEq V]

lemma loop_connected (w : ZMod p) : Relation.ReflTransGen (Adj (fun i : ZMod p => i) fun i => i + 1) 0 w := by
  have : ∀ i : ℕ, Relation.ReflTransGen (Adj (fun i : ZMod p => i) fun i => i + 1) 0 (i : ZMod p) := fun i => by
    induction i with
    | zero => rw [Nat.cast_zero]
    | succ i ih => exact ih.tail ⟨i, Or.inl ⟨rfl, by push_cast; rfl⟩⟩
  simpa using this w.val

/-- **The fraction of one loop** is the weight of the values that the map around it leaves in place. -/
theorem loop_fraction (σ : ZMod p → Equiv.Perm V) {π : ZMod p → V → ℝ}
    (hπ : IsModel (fun i => i) (fun i => i + 1) σ π) :
    IsGreatest {m | ∃ ν, Below (fun i => i) (fun i => i + 1) σ π ν ∧ ∑ g, ν g = m}
      (∑ x, if run (unroll σ) x p = x then π 0 x else 0) := by
  classical
  convert fraction hπ loop_connected ⟨0, rfl⟩ using 1
  exact sum_congr rfl fun x _ => if_congr (loop_section σ x).symm rfl rfl

end Loop

/-! ### The product of two loops -/

section Torus

variable {V : Type*} {p q : ℕ} [NeZero p] [NeZero q]

/-- The start of a step of the torus: the step `inl (i, j)` goes along the first loop, `inr (i, j)` along the
second. -/
def start : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → ZMod p × ZMod q
  | .inl w => w
  | .inr w => w

/-- The end of a step. -/
def stop : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → ZMod p × ZMod q
  | .inl w => (w.1 + 1, w.2)
  | .inr w => (w.1, w.2 + 1)

/-- The squares are flat. -/
def Flat (σ : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → Equiv.Perm V) : Prop :=
  ∀ i j x, σ (.inr (i + 1, j)) (σ (.inl (i, j)) x) = σ (.inl (i, j + 1)) (σ (.inr (i, j)) x)

/-- The map around the first loop through the root. -/
def around₁ (σ : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → Equiv.Perm V) (x : V) : V :=
  run (unroll fun i : ZMod p => σ (.inl (i, 0))) x p

/-- The map around the second loop through the root. -/
def around₂ (σ : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → Equiv.Perm V) (x : V) : V :=
  run (unroll fun j : ZMod q => σ (.inr (0, j))) x q

/-- **The common fixed values**: a section of the torus starts from x exactly when both maps leave x in place. -/
theorem torus_section {σ : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → Equiv.Perm V} (hf : Flat σ) (x : V) :
    (∃ g, IsSection start stop σ g ∧ g (0, 0) = x) ↔ around₁ σ x = x ∧ around₂ σ x = x := by
  constructor
  · rintro ⟨g, hg, h0⟩
    exact ⟨(loop_section _ x).1 ⟨fun i => g (i, 0), fun i => hg (.inl (i, 0)), h0⟩,
      (loop_section _ x).1 ⟨fun j => g (0, j), fun j => hg (.inr (0, j)), h0⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, ha0⟩ := (loop_section (fun i : ZMod p => σ (.inl (i, 0))) x).2 h1
    -- down the column of i, from the value a i
    let G : ZMod p → ℕ → V := fun i => run (unroll fun j : ZMod q => σ (.inr (i, j))) (a i)
    have hG : ∀ (j : ℕ) (i : ZMod p), G (i + 1) j = σ (.inl (i, (j : ZMod q))) (G i j) := fun j => by
      induction j with
      | zero => intro i; change a (i + 1) = _; rw [ha, Nat.cast_zero]; rfl
      | succ j ih =>
        intro i
        change σ (.inr (i + 1, (j : ZMod q))) (G (i + 1) j) =
          σ (.inl (i, ((j + 1 : ℕ) : ZMod q))) (σ (.inr (i, (j : ZMod q))) (G i j))
        rw [ih, hf, Nat.cast_succ]
    have hclose : ∀ i : ZMod p, G i q = a i := fun i => by
      have : ∀ k : ℕ, G (k : ZMod p) q = a (k : ZMod p) := fun k => by
        induction k with
        | zero => rw [Nat.cast_zero]; change run _ (a 0) q = a 0; rw [ha0]; exact h2
        | succ k ih => rw [Nat.cast_succ, hG, ih, ha, ZMod.natCast_self]
      simpa using this i.val
    refine ⟨fun w => G w.1 w.2.val, ?_, by simpa [G, run] using ha0⟩
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · change G (i + 1) j.val = σ (.inl (i, j)) (G i j.val)
      rw [hG, ZMod.natCast_zmod_val]
    · change G i (j + 1).val = σ (.inr (i, j)) (G i j.val)
      rw [val_succ]
      change run _ (a i) ((j.val + 1) % q) = _
      rw [run_mod (unroll_period _) (hclose i)]
      change unroll _ j.val _ = _
      unfold unroll
      rw [ZMod.natCast_zmod_val]
      rfl

lemma torus_connected (w : ZMod p × ZMod q) :
    Relation.ReflTransGen (Adj (start (p := p) (q := q)) stop) (0, 0) w := by
  have h1 : ∀ i : ℕ, Relation.ReflTransGen (Adj (start (p := p) (q := q)) stop) (0, 0) ((i : ZMod p), 0) :=
    fun i => by
      induction i with
      | zero => rw [Nat.cast_zero]
      | succ i ih => exact ih.tail ⟨.inl (i, 0), Or.inl ⟨rfl, by simp [stop]⟩⟩
  have h2 : ∀ (i : ℕ) (j : ℕ), Relation.ReflTransGen (Adj (start (p := p) (q := q)) stop) (0, 0)
      ((i : ZMod p), (j : ZMod q)) := fun i j => by
    induction j with
    | zero => rw [Nat.cast_zero]; exact h1 i
    | succ j ih => exact ih.tail ⟨.inr (i, j), Or.inl ⟨rfl, by simp [stop]⟩⟩
  simpa using h2 w.1.val w.2.val

variable [Fintype V] [DecidableEq V]

/-- **Proposition 4 (d)**: the fraction of the product is the weight of the values that both maps leave in
place. -/
theorem torus_fraction {σ : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → Equiv.Perm V} (hf : Flat σ)
    {π : ZMod p × ZMod q → V → ℝ} (hπ : IsModel start stop σ π) :
    IsGreatest {m | ∃ ν, Below start stop σ π ν ∧ ∑ g, ν g = m}
      (∑ x, if around₁ σ x = x ∧ around₂ σ x = x then π (0, 0) x else 0) := by
  classical
  convert fraction hπ torus_connected ⟨.inl (0, 0), rfl⟩ using 1
  exact sum_congr rfl fun x _ => if_congr (torus_section hf x).symm rfl rfl

/-- **The bounds**: f₁ + f₂ − 1 ≤ f ≤ min(f₁, f₂) for the fractions of the two loops through the root and of the
product. -/
theorem torus_bounds {σ : (ZMod p × ZMod q) ⊕ (ZMod p × ZMod q) → Equiv.Perm V} (hf : Flat σ)
    {π : ZMod p × ZMod q → V → ℝ} (hπ : IsModel start stop σ π) {f f₁ f₂ : ℝ}
    (h : IsGreatest {m | ∃ ν, Below start stop σ π ν ∧ ∑ g, ν g = m} f)
    (h₁ : IsGreatest {m | ∃ ν, Below (fun i : ZMod p => i) (fun i => i + 1) (fun i => σ (.inl (i, 0)))
      (fun i => π (i, 0)) ν ∧ ∑ g, ν g = m} f₁)
    (h₂ : IsGreatest {m | ∃ ν, Below (fun j : ZMod q => j) (fun j => j + 1) (fun j => σ (.inr (0, j)))
      (fun j => π (0, j)) ν ∧ ∑ g, ν g = m} f₂) :
    f₁ + f₂ - 1 ≤ f ∧ f ≤ min f₁ f₂ := by
  rw [h.unique (torus_fraction hf hπ),
    h₁.unique (loop_fraction (fun i : ZMod p => σ (.inl (i, 0))) (π := fun i => π (i, 0))
      ⟨fun i => hπ.1 (i, 0), fun i a => hπ.2 (.inl (i, 0)) a⟩),
    h₂.unique (loop_fraction (fun j : ZMod q => σ (.inr (0, j))) (π := fun j => π (0, j))
      ⟨fun j => hπ.1 (0, j), fun j a => hπ.2 (.inr (0, j)) a⟩)]
  have p0 := (hπ.1 (0, 0)).1
  change (∑ x, if around₁ σ x = x then π (0, 0) x else 0) + (∑ x, if around₂ σ x = x then π (0, 0) x else 0) - 1
      ≤ _ ∧ _ ≤ min (∑ x, if around₁ σ x = x then π (0, 0) x else 0)
        (∑ x, if around₂ σ x = x then π (0, 0) x else 0)
  refine ⟨?_, le_min (sum_le_sum fun x _ => ?_) (sum_le_sum fun x _ => ?_)⟩
  · rw [← (hπ.1 (0, 0)).2, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have := p0 x
    by_cases h1 : around₁ σ x = x <;> by_cases h2 : around₂ σ x = x <;> simp [h1, h2, this]
  · have := p0 x
    by_cases h1 : around₁ σ x = x <;> by_cases h2 : around₂ σ x = x <;> simp [h1, h2, this]
  · have := p0 x
    by_cases h1 : around₁ σ x = x <;> by_cases h2 : around₂ σ x = x <;> simp [h1, h2, this]

end Torus

end TorusFraction
