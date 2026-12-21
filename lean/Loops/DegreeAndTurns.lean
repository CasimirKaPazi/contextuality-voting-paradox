/-
  *Runs, Models and Grounds of a Loop* (`notes/loops/runs-models-grounds.md`),
  Section 4a: the degree of a model and the number of turns.

  Setting. A loop with m values in circular order whose steps are functions
  that keep the order. Once around the loop, lifted from the circle to the
  line, is a nondecreasing F : ℤ → ℤ with F (x + m) = F x + m (`Lift`). A run
  closes after k turns with winding W when F^k x = x + W m (`Closes`). A model
  is a lottery on the m values that F leaves in place, stated as an
  expectation (`Model`), and its degree is the expected displacement in
  turns, Σ π(x) (F x − x) / m (`degree`).

  * `one_degree`: two runs that close have the same W/k.
  * `lowest_terms`: a run that closes after k turns and not before has k and
    W without common divisor.
  * `exists_closed`: some run closes, after at most m turns.
  * `degree_eq`: every model has the degree W/k of the closed runs.
  * `section_iff`: there is a section exactly when the degree of a model is a
    whole number.
  * `same_degree`: without the order the degree decides nothing: two models of
    one loop of two contexts and two values, both of degree 1/2, one a mixture
    of two sections and one whose supports have no section.

  These are the elementary facts about Poincaré's rotation number, for
  finitely many values. The composition of the steps of the loop into F is
  not repeated here.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace DegreeAndTurns

/-- Once around the loop, lifted to the line. -/
structure Lift (m : ℕ) (F : ℤ → ℤ) : Prop where
  pos : 0 < m
  mono : Monotone F
  turn : ∀ x, F (x + m) = F x + m

/-- The run from x closes after k turns with winding W. -/
def Closes (m : ℕ) (F : ℤ → ℤ) (x : ℤ) (k : ℕ) (W : ℤ) : Prop := F^[k] x = x + W * m

variable {m : ℕ} {F : ℤ → ℤ}

lemma Lift.turns (h : Lift m F) (x j : ℤ) : F (x + j * m) = F x + j * m := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show x + ((i : ℤ) + 1) * m = x + i * m + m by ring, h.turn, ih]; ring
  | pred i ih =>
    have := h.turn (x + (-(i : ℤ) - 1) * m)
    rw [show x + (-(i : ℤ) - 1) * m + m = x + -(i : ℤ) * m by ring, ih] at this
    linarith

lemma Lift.iter_turns (h : Lift m F) (n : ℕ) (x j : ℤ) : F^[n] (x + j * m) = F^[n] x + j * m := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, h.turns, ih, Function.iterate_succ_apply]

lemma Closes.mul (h : Lift m F) {x : ℤ} {k : ℕ} {W : ℤ} (c : Closes m F x k W) (n : ℕ) :
    F^[k * n] x = x + n * W * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, c, h.iter_turns, ih]; push_cast; ring

/-- Runs that start less than a turn apart stay within a turn. -/
lemma near (h : Lift m F) {x y : ℤ} (h1 : x ≤ y) (h2 : y ≤ x + m) (n : ℕ) :
    F^[n] x ≤ F^[n] y ∧ F^[n] y ≤ F^[n] x + m := by
  refine ⟨h.mono.iterate n h1, ?_⟩
  have := h.mono.iterate n h2
  have e := h.iter_turns n x 1
  simp only [one_mul] at e
  rwa [e] at this

/-- Displacements of any two runs differ by at most a turn. -/
lemma disp_near (h : Lift m F) (x y : ℤ) (n : ℕ) :
    |(F^[n] y - y) - (F^[n] x - x)| ≤ m := by
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
  set j := (y - x) / m
  have e : y = (x + (y - x) % m) + j * m := by
    have := Int.emod_add_mul_ediv (y - x) m
    linarith [mul_comm (m : ℤ) j]
  have a := Int.emod_nonneg (y - x) hm.ne'
  have b := Int.emod_lt_of_pos (y - x) hm
  have d : F^[n] y - y = F^[n] (x + (y - x) % m) - (x + (y - x) % m) := by
    conv_lhs => rw [e, h.iter_turns]
    ring
  obtain ⟨p, q⟩ := near h (x := x) (y := x + (y - x) % m) (by linarith) (by linarith) n
  rw [d, abs_le]
  constructor <;> linarith

/-- **One degree.** Closed runs all have the same winding per turn. -/
theorem one_degree (h : Lift m F) {x y : ℤ} {k l : ℕ} {W V : ℤ} (hx : Closes m F x k W)
    (hy : Closes m F y l V) : W * l = V * k := by
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
  by_contra hne
  have a := hx.mul h (l * 2)
  have b := hy.mul h (k * 2)
  have d := disp_near h x y (k * (l * 2))
  rw [a, show k * (l * 2) = l * (k * 2) by ring, b] at d
  push_cast at d
  rw [show (y + (k : ℤ) * 2 * V * m - y) - (x + l * 2 * W * m - x) = 2 * (V * k - W * l) * m by ring,
    abs_mul, abs_of_pos hm] at d
  have h1 : 1 ≤ |V * k - W * l| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hne))
  rw [abs_mul] at d
  norm_num at d
  nlinarith

/-- A nondecreasing map that returns to x returns at once. -/
lemma returns_at_once {G : ℤ → ℤ} (hG : Monotone G) {x : ℤ} {g : ℕ} (hg : 0 < g)
    (hx : G^[g] x = x) : G x = x := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  rcases lt_trichotomy (G x) x with hlt | he | hgt
  · have : ∀ n, G^[n + 1] x ≤ G x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply']; exact hG (ih.trans hlt.le)
    linarith [this n]
  · exact he
  · have : ∀ n, G x ≤ G^[n + 1] x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply']; exact hG (hgt.le.trans ih)
    linarith [this n]

/-- A run that closes after g·k turns with winding g·W closes after k turns. -/
lemma closes_sooner (h : Lift m F) {x : ℤ} {g k : ℕ} {W : ℤ} (hg : 0 < g)
    (c : Closes m F x (k * g) (g * W)) : Closes m F x k W := by
  have hG : Monotone fun y => F^[k] y - W * m := fun a b hab =>
    sub_le_sub_right (h.mono.iterate k hab) _
  have it : ∀ n : ℕ, (fun y => F^[k] y - W * m)^[n] x = F^[k * n] x - n * W * m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have := h.iter_turns k (F^[k * n] x) (-(n * W))
      rw [show F^[k * n] x - n * W * m = F^[k * n] x + -(n * W) * m by ring, this,
        ← Function.iterate_add_apply, show k * (n + 1) = k + k * n by ring]
      push_cast; ring
  have := returns_at_once hG hg (by rw [it, c]; ring)
  unfold Closes
  linarith

/-- **Lowest terms.** If the run closes after k turns and not before, k and
    the winding have no common divisor. -/
theorem lowest_terms (h : Lift m F) {x : ℤ} {k : ℕ} {W : ℤ} (hk : 0 < k) (c : Closes m F x k W)
    (first : ∀ j, 0 < j → j < k → ∀ V, ¬ Closes m F x j V) : Int.gcd k W = 1 := by
  set g := Int.gcd k W
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hk.ne')
  obtain ⟨a, ha⟩ : g ∣ k := by exact_mod_cast Int.gcd_dvd_left (k : ℤ) W
  obtain ⟨b, hb⟩ : (g : ℤ) ∣ W := Int.gcd_dvd_right (k : ℤ) W
  have hc : Closes m F x a b := closes_sooner h hg (by rw [mul_comm a g, ← ha, ← hb]; exact c)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  by_contra h1
  exact first a ha0 (by rw [ha]; exact lt_mul_of_one_lt_left ha0 (by omega)) b hc

/-- Some run closes, after at most m turns. -/
theorem exists_closed (h : Lift m F) : ∃ x k W, 0 < k ∧ k ≤ m ∧ Closes m F x k W := by
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
  have : ∃ a ∈ range (m + 1), ∃ b ∈ range (m + 1), a ≠ b ∧ F^[a] 0 % m = F^[b] 0 % m := by
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.Ico (0 : ℤ) m)
    · simp
    · intro a _
      simp [Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm]
  obtain ⟨a, ha, b, hb, hab, he⟩ := this
  simp only [mem_range] at ha hb
  wlog hlt : a < b generalizing a b
  · apply this b a <;> first | exact hab.symm | exact he.symm | omega
  obtain ⟨W, hW⟩ : (m : ℤ) ∣ F^[b] 0 - F^[a] 0 := Int.ModEq.dvd he
  refine ⟨F^[a] 0, b - a, W, by omega, by omega, ?_⟩
  unfold Closes
  rw [← Function.iterate_add_apply, show b - a + a = b by omega]
  linarith [mul_comm (m : ℤ) W]

/-- A model: a lottery on the m values that F leaves in place. -/
structure Model (m : ℕ) (F : ℤ → ℤ) (π : ℕ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ π x
  total : ∑ x ∈ range m, π x = 1
  rest : ∀ g : ℤ → ℝ, (∀ x, g (x + m) = g x) →
    ∑ x ∈ range m, π x * g (F x) = ∑ x ∈ range m, π x * g x

/-- The expected displacement, in turns. -/
noncomputable def degree (m : ℕ) (F : ℤ → ℤ) (π : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range m, π x * ((F x - x : ℤ) : ℝ) / m

lemma disp_iter (h : Lift m F) {π : ℕ → ℝ} (hπ : Model m F π) (n : ℕ) :
    ∑ x ∈ range m, π x * ((F^[n] x - x : ℤ) : ℝ) = n * ∑ x ∈ range m, π x * ((F x - x : ℤ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r := hπ.rest (fun x => ((F^[n] x - x : ℤ) : ℝ)) (fun x => by
      have := h.iter_turns n x 1
      simp only [one_mul] at this
      simp only [this]; congr 1; ring)
    rw [ih] at r
    have : ∀ x ∈ range m, π x * ((F^[n + 1] x - x : ℤ) : ℝ) =
        π x * ((F^[n] (F x) - F x : ℤ) : ℝ) + π x * ((F x - x : ℤ) : ℝ) := by
      intro x _
      rw [Function.iterate_succ_apply]; push_cast; ring
    rw [sum_congr rfl this, sum_add_distrib, r]; push_cast; ring

/-- **The degree of every model** is the winding per turn of the closed runs. -/
theorem degree_eq (h : Lift m F) {π : ℕ → ℝ} (hπ : Model m F π) {x : ℤ} {k : ℕ} {W : ℤ}
    (hk : 0 < k) (c : Closes m F x k W) : degree m F π = W / k := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set S := ∑ x ∈ range m, π x * ((F x - x : ℤ) : ℝ) with hS
  have hd : degree m F π = S / m := by rw [degree, ← sum_div]
  have key : ∀ n : ℕ, (n : ℝ) * |k * S - W * m| ≤ m := by
    intro n
    have e : (n : ℝ) * (k * S - W * m) =
        ∑ y ∈ range m, π y * (((F^[k * n] y - y) - (F^[k * n] x - x) : ℤ) : ℝ) := by
      have a := disp_iter h hπ (k * n)
      have b : ∑ y ∈ range m, π y * ((F^[k * n] x - x : ℤ) : ℝ) = n * W * m := by
        rw [← sum_mul, hπ.total, c.mul h n]; push_cast; ring
      have : ∀ y ∈ range m, π y * (((F^[k * n] y - y) - (F^[k * n] x - x) : ℤ) : ℝ) =
          π y * ((F^[k * n] y - y : ℤ) : ℝ) - π y * ((F^[k * n] x - x : ℤ) : ℝ) := by
        intro y _; push_cast; ring
      rw [sum_congr rfl this, sum_sub_distrib, a, b, ← hS, Nat.cast_mul]; ring
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, e]
    calc _ ≤ ∑ y ∈ range m, |π y * (((F^[k * n] y - y) - (F^[k * n] x - x) : ℤ) : ℝ)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ range m, π y * m := by
          apply sum_le_sum
          intro y _
          rw [abs_mul, abs_of_nonneg (hπ.nonneg y)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast disp_near h x y (k * n)) (hπ.nonneg y)
      _ = m := by rw [← sum_mul, hπ.total, one_mul]
  have z : |(k : ℝ) * S - W * m| = 0 := by
    by_contra hne
    have hp : 0 < |(k : ℝ) * S - W * m| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / |(k : ℝ) * S - W * m|)
    rw [div_lt_iff₀ hp] at hn
    linarith [key n]
  have := abs_eq_zero.mp z
  rw [hd, div_eq_div_iff hm.ne' hk'.ne']
  linarith

/-- **A section exactly when the degree is whole.** -/
theorem section_iff (h : Lift m F) {π : ℕ → ℝ} (hπ : Model m F π) :
    (∃ x W, Closes m F x 1 W) ↔ ∃ W : ℤ, degree m F π = W := by
  constructor
  · rintro ⟨x, W, c⟩
    exact ⟨W, by rw [degree_eq h hπ one_pos c]; simp⟩
  · rintro ⟨V, hV⟩
    obtain ⟨x, k, W, hk, -, c⟩ := exists_closed h
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [degree_eq h hπ hk c, div_eq_iff hk'] at hV
    have e : W = k * V := by have : W = V * k := by exact_mod_cast hV
                             linarith
    exact ⟨x, V, closes_sooner h hk (by rw [one_mul, ← e]; exact c)⟩

/-! ### Without the order -/

/-- Two contexts on two values; a table of chances for each. Changing the
    value is half a turn forward. -/
def Marg (e : Fin 2 → Bool → Bool → ℚ) : Prop :=
  (∀ i x y, 0 ≤ e i x y) ∧ (∀ i, ∑ x, ∑ y, e i x y = 1) ∧
    (∀ y, ∑ x, e 0 x y = ∑ z, e 1 y z) ∧ ∀ x, ∑ z, e 1 z x = ∑ y, e 0 x y

def deg2 (e : Fin 2 → Bool → Bool → ℚ) : ℚ := ∑ i, ∑ x, ∑ y, if x = y then 0 else e i x y / 2

/-- Stay, then half a turn. -/
def turning : Fin 2 → Bool → Bool → ℚ := fun i x y => if (x = y) = (i = 0) then 1 / 2 else 0

/-- Half the time stay twice, half the time go half a turn twice. -/
def shared : Fin 2 → Bool → Bool → ℚ := fun _ _ _ => 1 / 4

theorem same_degree : Marg turning ∧ Marg shared ∧ deg2 turning = 1 / 2 ∧ deg2 shared = 1 / 2 ∧
    (¬ ∃ x y, turning 0 x y ≠ 0 ∧ turning 1 y x ≠ 0) ∧
    ∃ g : Bool → Bool → ℚ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, shared 0 x y = g x y) ∧
      ∀ y x, shared 1 y x = g x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => 1 / 4, ?_, ?_, ?_⟩ <;>
    simp [Marg, turning, shared, deg2, Fin.forall_fin_two, Fin.sum_univ_two] <;> norm_num

end DegreeAndTurns
