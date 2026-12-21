module

public import Mathlib
public import Loops.TorusPaths

@[expose] public section

/-!
# Which degrees occur

*More than Loops* (`notes/loops/more-than-loops.md`, Section 8c), Proposition 13a. Three alternatives, `n` voters; a
profile is a point of `ι → ZMod 6` (each voter at one of the six rankings, read round the hexagon), and a rule
`F : (ι → ZMod 6) → ZMod 6` has small steps (`TorusPaths.Small`) and is unanimous (`Unanimous`). The total of the loop in
which voter `i` goes once round is `TorusPaths.deg`, six times the degree `d i` (`Degrees`). Let `D` be the sum of the
degrees and `n₀` the number of voters of degree zero, and let `need` be 0, 5, 5, 4, 3, 4 as `D` is 1, 0, 2, 3, 4, 5
modulo 6.

* `degrees_exist`: the total of every loop is a multiple of six, so the degrees are whole numbers.
* `necessary`: every `|d i| ≤ 1` and `need D ≤ n₀`.
* `sufficient`: for every such vector there is a rule, `build d`.
* `degrees_iff`: **the two together, Proposition 13a**.
* `five_sums`: for five voters the sums that occur are 1, 0, −1, −2 and −5.
* `equal_degrees`: a rule whose voters all have the same degree exists exactly when there is one voter or at least five;
  `build_symm`: the rule built for equal degrees (degree zero, for five voters or more) treats all voters alike.

The proof differs from the note's in its form, not in substance.

*Necessity.* In place of the heights on `ℤⁿ` and McShane's extension, the voters go forward one after another from the
profile where all stand at `a` to the one where all stand at `a + 1` (`walk`, made of the commuting steps
`TorusPaths.act`). A voter of degree ±1 steps by exactly `d i` everywhere, since a loop of six steps of size at most one
with total ±6 has no other step (`step_fixed`). So each of these six walks has a total `T a` with `|T a − D| ≤ n₀`, it is
`≡ 1` modulo 6 by unanimity, and the six totals add up to `6 D` by `TorusPaths.turns`. The numbers `T a − D` are the steps
of the note's `E`, and what remains is arithmetic (`six_steps`).

*Sufficiency.* The note's minimum over the integer points reduces, voter by voter, to a closed form: for a voter of degree
±1 the inner minimum is `± (xᵢ − a)`, for one of degree 0 it is the distance `δ` of `xᵢ − a` from a multiple of six. So
`build d x = Σ dᵢ xᵢ + min over a of (E a + Σ over the voters of degree zero of δ (xᵢ − a))`, read modulo 6, with `E` a
table for each residue of `D` (`E`: steps 0; ±3; four 2s and two −4s; five 1s and one −5, and the negatives). This is
defined on the profiles directly, with no lift.
-/

namespace DegreeVectors

open Finset TorusPaths

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The steps of a rule, forward, back or none. -/
abbrev steps (F : (ι → ZMod 6) → ZMod 6) : (ι → ZMod 6) → ι → ℤ := fun x i => step (F x) (F (x + e i))

/-- A common place is returned. -/
def Unanimous (F : (ι → ZMod 6) → ZMod 6) : Prop := ∀ k : ZMod 6, F (fun _ => k) = k

/-- The total of the loop of voter `i` is six times `d i`. -/
def Degrees (F : (ι → ZMod 6) → ZMod 6) (d : ι → ℤ) : Prop := ∀ i, deg (steps F) i 0 = 6 * d i

/-- The least number of voters of degree zero, by the residue of the sum of the degrees. -/
def need (r : ZMod 6) : ℕ := match r.val with
  | 1 => 0
  | 3 => 4
  | 4 => 3
  | 5 => 4
  | _ => 5

lemma step_of (a : ZMod 6) (t : ℤ) (ht : |t| ≤ 1) : step a (a + t) = t := by
  rw [abs_le] at ht
  have : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl | rfl <;> revert a <;> decide

/-! ### Necessity -/

variable {F : (ι → ZMod 6) → ZMod 6} {d : ι → ℤ}

omit [Fintype ι] in
lemma deg_expand (F : (ι → ZMod 6) → ZMod 6) (i : ι) (y : ι → ZMod 6) :
    deg (steps F) i y = ∑ k ∈ range 6, step (F (y + (k : ℕ) • e i)) (F (y + ((k + 1 : ℕ)) • e i)) := by
  rw [deg]
  refine sum_congr rfl fun k _ => ?_
  rw [succ_nsmul, ← add_assoc]

omit [Fintype ι] in
lemma deg_dvd (hF : Small F) (i : ι) : (6 : ℤ) ∣ deg (steps F) i 0 := by
  have sm : ∀ k : ℕ, ((step (F ((0 : ι → ZMod 6) + k • e i)) (F (0 + (k + 1 : ℕ) • e i)) : ℤ) : ZMod 6) =
      F (0 + (k + 1 : ℕ) • e i) - F (0 + k • e i) := fun k => by
    have := hF ((0 : ι → ZMod 6) + k • e i) i
    rw [succ_nsmul, ← add_assoc]
    exact step_spec _ _ this
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 ?_
  rw [deg_expand]
  push_cast
  rw [sum_congr rfl fun k _ => sm k, sum_range_sub (fun k => F ((0 : ι → ZMod 6) + k • e i)), turn_zero]
  simp

omit [Fintype ι] in
lemma deg_abs (F : (ι → ZMod 6) → ZMod 6) (i : ι) (y : ι → ZMod 6) : |deg (steps F) i y| ≤ 6 := by
  rw [deg]
  calc |∑ k ∈ range 6, steps F (y + (k : ℕ) • e i) i| ≤ ∑ k ∈ range 6, |steps F (y + (k : ℕ) • e i) i| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range 6, (1 : ℤ) := sum_le_sum fun k _ => step_abs _ _
    _ = 6 := by simp

omit [Fintype ι] in
/-- The totals of the loops are multiples of six: the degrees are whole numbers. -/
theorem degrees_exist (hF : Small F) : ∃ d, Degrees F d :=
  ⟨fun i => deg (steps F) i 0 / 6, fun i => (Int.mul_ediv_cancel' (deg_dvd hF i)).symm⟩

omit [Fintype ι] in
lemma degree_abs (hd : Degrees F d) (i : ι) : |d i| ≤ 1 := by
  have := deg_abs F i 0
  rw [hd, abs_le] at this
  rw [abs_le]; omega

/-- A voter of degree ±1 steps by exactly its degree, everywhere. -/
lemma step_fixed (hF : Small F) (hd : Degrees F d) (i : ι) (h0 : d i ≠ 0) (y : ι → ZMod 6) :
    steps F y i = d i := by
  have a := deg_const (rule_flat hF) i y
  rw [hd, deg] at a
  simp only [sum_range_succ, sum_range_zero, zero_add, zero_smul, add_zero] at a
  have b := degree_abs hd i
  have s := fun k : ℕ => step_abs (F (y + k • e i)) (F (y + k • e i + e i))
  have s0 := step_abs (F y) (F (y + e i))
  have s1 := s 1; have s2 := s 2; have s3 := s 3; have s4 := s 4; have s5 := s 5
  simp only [abs_le] at *
  show step (F y) (F (y + e i)) = d i
  omega

/-- All voters of `s` take one step forward, one after another. -/
noncomputable def walk (hF : Small F) (s : Finset ι) : Equiv.Perm ((ι → ZMod 6) × ℤ) :=
  all (rule_flat hF) (fun i => Multiplicative.ofAdd (if i ∈ s then (1 : ℤ) else 0))

lemma walk_empty (hF : Small F) : walk hF (∅ : Finset ι) = 1 := by
  have : (fun i : ι => Multiplicative.ofAdd (if i ∈ (∅ : Finset ι) then (1 : ℤ) else 0)) = 1 := by
    funext i; simp
  rw [walk, this, map_one]

lemma walk_insert (hF : Small F) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    walk hF (insert a s) = act (steps F) a * walk hF s := by
  have split : (fun i => Multiplicative.ofAdd (if i ∈ insert a s then (1 : ℤ) else 0)) =
      Pi.mulSingle a (Multiplicative.ofAdd (1 : ℤ)) * fun i => Multiplicative.ofAdd (if i ∈ s then (1 : ℤ) else 0) := by
    funext i
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi]
  rw [walk, split, map_mul, all_single, zpow_one]
  rfl

/-- The walk of `s`: where it ends, how far its total is from the degrees of `s`, and its total modulo 6. -/
lemma along (hF : Small F) (hd : Degrees F d) (s : Finset ι) (q : (ι → ZMod 6) × ℤ) :
    (walk hF s q).1 = q.1 + ∑ i ∈ s, e i ∧
    |(walk hF s q).2 - q.2 - ∑ i ∈ s, d i| ≤ #(s.filter fun i => d i = 0) ∧
    (((walk hF s q).2 - q.2 : ℤ) : ZMod 6) = F (walk hF s q).1 - F q.1 := by
  induction s using Finset.induction_on with
  | empty => simp [walk_empty]
  | insert a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [walk_insert hF ha, Equiv.Perm.mul_apply]
    set r := walk hF s q
    have hs := step_spec _ _ (hF r.1 a)
    simp only [act, Equiv.coe_fn_mk]
    refine ⟨by rw [h1, sum_insert ha]; abel, ?_, ?_⟩
    · rw [sum_insert ha, filter_insert]
      by_cases h0 : d a = 0
      · rw [ite_eq_left h0, card_insert_of_notMem (fun h => ha (mem_filter.1 h).1)]
        have := step_abs (F r.1) (F (r.1 + e a))
        rw [h0]
        rw [abs_le] at *
        push_cast
        constructor <;> linarith
      · rw [ite_eq_right h0]
        rw [step_fixed hF hd a h0 r.1]
        convert h2 using 2
        ring
    · push_cast
      rw [hs]
      push_cast at h3
      linear_combination h3

lemma sum_e : ∑ i, (e i : ι → ZMod 6) = fun _ => 1 := by
  funext j; simp [e, Finset.sum_apply, Pi.single_apply]

lemma walk_pow (hF : Small F) (hd : Degrees F d) (a : ℕ) :
    ((walk hF univ ^ a) (0, 0)).1 = fun _ => (a : ZMod 6) := by
  induction a with
  | zero => funext j; simp
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, (along hF hd univ _).1, ih, sum_e]
    funext j; simp

lemma walk_six (hF : Small F) (hd : Degrees F d) :
    ((walk hF univ ^ 6) (0, 0)).2 = 6 * ∑ i, d i := by
  have a : walk hF univ ^ 6 = all (rule_flat hF) (fun i : ι => Multiplicative.ofAdd (((6 : ℕ) : ℤ) * 1)) := by
    rw [walk, ← map_pow]
    congr 1
    funext i
    simp only [mem_univ, Pi.pow_apply, ← ofAdd_nsmul]
    norm_num
  rw [a, turns (rule_flat hF) (fun _ => 1), up_zpow]
  simp only [one_mul, zero_add]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => hd i

/-- Six whole numbers `≡ 1` modulo 6, each within `n0` of `D`, with sum `6 D`: then `need D ≤ n0`. -/
lemma six_steps (D n0 : ℤ) (T : ℕ → ℤ) (h1 : ∀ a < 6, (6 : ℤ) ∣ T a - 1) (h2 : ∀ a < 6, |T a - D| ≤ n0)
    (h3 : ∑ a ∈ range 6, T a = 6 * D) : (need (D : ZMod 6) : ℤ) ≤ n0 := by
  simp only [sum_range_succ, sum_range_zero, zero_add] at h3
  have a0 := h1 0 (by norm_num); have a1 := h1 1 (by norm_num); have a2 := h1 2 (by norm_num)
  have a3 := h1 3 (by norm_num); have a4 := h1 4 (by norm_num); have a5 := h1 5 (by norm_num)
  have b0 := h2 0 (by norm_num); have b1 := h2 1 (by norm_num); have b2 := h2 2 (by norm_num)
  have b3 := h2 3 (by norm_num); have b4 := h2 4 (by norm_num); have b5 := h2 5 (by norm_num)
  simp only [abs_le] at b0 b1 b2 b3 b4 b5
  rw [show (D : ZMod 6) = ((D % 6 : ℤ) : ZMod 6) from (ZMod.intCast_mod D 6).symm]
  have : D % 6 = 0 ∨ D % 6 = 1 ∨ D % 6 = 2 ∨ D % 6 = 3 ∨ D % 6 = 4 ∨ D % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> rw [h]
  · show ((5 : ℕ) : ℤ) ≤ n0; omega
  · show ((0 : ℕ) : ℤ) ≤ n0; omega
  · show ((5 : ℕ) : ℤ) ≤ n0; omega
  · show ((4 : ℕ) : ℤ) ≤ n0; omega
  · show ((3 : ℕ) : ℤ) ≤ n0; omega
  · show ((4 : ℕ) : ℤ) ≤ n0; omega

/-- **Proposition 13a, necessity.** -/
theorem necessary (hF : Small F) (hU : Unanimous F) (hd : Degrees F d) :
    (∀ i, |d i| ≤ 1) ∧ need ((∑ i, d i : ℤ) : ZMod 6) ≤ #{i | d i = 0} := by
  refine ⟨degree_abs hd, ?_⟩
  let T : ℕ → ℤ := fun a => ((walk hF univ ^ (a + 1)) (0, 0)).2 - ((walk hF univ ^ a) (0, 0)).2
  have st : ∀ a, (walk hF univ ^ (a + 1)) (0, 0) = walk hF univ ((walk hF univ ^ a) (0, 0)) := fun a => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have h1 : ∀ a < 6, (6 : ℤ) ∣ T a - 1 := fun a _ => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 ?_
    have := (along hF hd univ ((walk hF univ ^ a) (0, 0))).2.2
    rw [← st, walk_pow hF hd, walk_pow hF hd, hU, hU] at this
    push_cast
    simp only [T]
    rw [this]
    push_cast
    ring
  have h2 : ∀ a < 6, |T a - ∑ i, d i| ≤ (#{i | d i = 0} : ℤ) := fun a _ => by
    have := (along hF hd univ ((walk hF univ ^ a) (0, 0))).2.1
    rw [← st] at this
    exact this
  have h3 : ∑ a ∈ range 6, T a = 6 * ∑ i, d i := by
    rw [sum_range_sub (fun a => ((walk hF univ ^ a) (0, 0)).2), walk_six hF hd]
    simp
  exact_mod_cast six_steps _ _ T h1 h2 h3

/-! ### Sufficiency -/

/-- The distance from a multiple of six. -/
def δ (t : ZMod 6) : ℕ := min t.val (6 - t.val)

/-- The values of `E` on the hexagon, by the residue of the sum of the degrees. -/
def E (r a : ZMod 6) : ℤ :=
  (![![0, 1, 2, 3, 4, 5], ![0, 0, 0, 0, 0, 0], ![0, -1, -2, -3, -4, -5], ![0, -2, -4, -6, -8, -4],
    ![0, 3, 0, 3, 0, 3], ![0, 2, 4, 6, 8, 4]] : Fin 6 → Fin 6 → ℤ) r a

lemma E_cast : ∀ r a : ZMod 6, ((E r a : ℤ) : ZMod 6) = (1 - r) * a := by decide

lemma E_lip : ∀ r a c : ZMod 6, E r c ≤ E r a + need r * δ (c - a) := by decide

lemma δ_step : ∀ t : ZMod 6, δ (t + 1) ≤ δ t + 1 ∧ δ t ≤ δ (t + 1) + 1 := by decide

lemma δ_zero : δ 0 = 0 := rfl

/-- The voters of degree zero. -/
def zeros (d : ι → ℤ) : Finset ι := univ.filter fun i => d i = 0

/-- The part of the height that the voters of degree zero carry. -/
def g (d : ι → ℤ) (x : ι → ZMod 6) : ℤ :=
  univ.inf' univ_nonempty fun a : ZMod 6 => E ((∑ i, d i : ℤ) : ZMod 6) a + ∑ i ∈ zeros d, (δ (x i - a) : ℤ)

/-- The rule built for the degrees `d`. -/
def build (d : ι → ℤ) (x : ι → ZMod 6) : ZMod 6 := ∑ i, (d i : ZMod 6) * x i + (g d x : ZMod 6)

omit [Fintype ι] in
lemma sum_e_split {R : Type*} [AddCommGroup R] (S : Finset ι) (φ : ι → ZMod 6 → R) (x : ι → ZMod 6) (i : ι) :
    ∑ j ∈ S, φ j ((x + e i : ι → ZMod 6) j) = ∑ j ∈ S, φ j (x j) + if i ∈ S then φ i (x i + 1) - φ i (x i) else 0 := by
  have off : ∀ j, j ≠ i → (x + e i : ι → ZMod 6) j = x j := fun j hj => by simp [e, hj]
  split_ifs with hi
  · rw [← add_sum_erase S _ hi, ← add_sum_erase S _ hi, sum_congr rfl fun j hj => by rw [off j (ne_of_mem_erase hj)]]
    simp [e]
    abel
  · rw [sum_congr rfl fun j hj => by rw [off j (fun h => hi (h ▸ hj))], add_zero]

lemma inf'_lip (f f' : ZMod 6 → ℤ) (h : ∀ a, f' a ≤ f a + 1) :
    univ.inf' univ_nonempty f' ≤ univ.inf' univ_nonempty f + 1 := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_inf' (univ_nonempty (α := ZMod 6)) f
  rw [ha]
  exact (inf'_le _ (mem_univ a)).trans (h a)

lemma g_step (d : ι → ℤ) (x : ι → ZMod 6) (i : ι) :
    (g d (x + e i) ≤ g d x + 1 ∧ g d x ≤ g d (x + e i) + 1) ∧ (d i ≠ 0 → g d (x + e i) = g d x) := by
  have split := fun a : ZMod 6 => sum_e_split (zeros d) (fun _ y => (δ (y - a) : ℤ)) x i
  refine ⟨⟨inf'_lip _ _ fun a => ?_, inf'_lip _ _ fun a => ?_⟩, fun h0 => ?_⟩
  · rw [split a]
    split_ifs
    · have := (δ_step (x i - a)).1
      rw [show x i + 1 - a = x i - a + 1 by ring]
      push_cast at this ⊢
      linarith
    · linarith
  · rw [split a]
    split_ifs
    · have := (δ_step (x i - a)).2
      rw [show x i + 1 - a = x i - a + 1 by ring]
      push_cast at this ⊢
      linarith
    · linarith
  · have hi : i ∉ zeros d := by simp [zeros, h0]
    unfold g
    congr 1
    funext a
    rw [split a, ite_eq_right hi, add_zero]

/-- One step of the built rule: it moves by `t`, a whole number of size at most one. -/
lemma build_step (hd1 : ∀ i, |d i| ≤ 1) (x : ι → ZMod 6) (i : ι) :
    build d (x + e i) = build d x + ((d i + g d (x + e i) - g d x : ℤ) : ZMod 6) ∧
    |d i + g d (x + e i) - g d x| ≤ 1 := by
  obtain ⟨⟨l1, l2⟩, l3⟩ := g_step d x i
  constructor
  · unfold build
    rw [sum_e_split univ (fun j y => (d j : ZMod 6) * y) x i, ite_eq_left (mem_univ i)]
    push_cast
    ring
  · by_cases h0 : d i = 0
    · rw [h0, abs_le]; constructor <;> linarith
    · rw [l3 h0, add_sub_cancel_right]; exact hd1 i

lemma build_small (hd1 : ∀ i, |d i| ≤ 1) : Small (build d) := fun x i => by
  obtain ⟨a, b⟩ := build_step hd1 x i
  rw [abs_le] at b
  have : d i + g d (x + e i) - g d x = -1 ∨ d i + g d (x + e i) - g d x = 0 ∨ d i + g d (x + e i) - g d x = 1 := by
    omega
  rcases this with h | h | h <;> rw [h] at a <;> rw [a]
  · right; right; push_cast; ring
  · left; simp
  · right; left; simp

omit [DecidableEq ι] in
lemma build_unanimous (hn : need ((∑ i, d i : ℤ) : ZMod 6) ≤ #{i | d i = 0}) : Unanimous (build d) := fun k => by
  set r : ZMod 6 := ((∑ i, d i : ℤ) : ZMod 6)
  have hg : g d (fun _ => k) = E r k := by
    unfold g
    refine le_antisymm ((inf'_le _ (mem_univ k)).trans (by simp only [sub_self, δ_zero, Nat.cast_zero, sum_const_zero, add_zero]; exact le_rfl)) (le_inf' _ _ fun a _ => ?_)
    rw [sum_const, nsmul_eq_mul]
    have := E_lip r a k
    have hz : (need r : ℤ) ≤ #(zeros d) := by exact_mod_cast hn
    have : (need r : ℤ) * δ (k - a) ≤ #(zeros d) * δ (k - a) := mul_le_mul_of_nonneg_right hz (by positivity)
    simp only [r] at *
    linarith
  unfold build
  rw [hg, E_cast, ← sum_mul]
  simp only [r]
  push_cast
  ring

lemma build_degrees (hd1 : ∀ i, |d i| ≤ 1) : Degrees (build d) d := fun i => by
  rw [deg_expand]
  have t : ∀ k : ℕ, step (build d ((0 : ι → ZMod 6) + k • e i)) (build d (0 + (k + 1 : ℕ) • e i)) =
      d i + (g d (0 + (k + 1 : ℕ) • e i) - g d (0 + k • e i)) := fun k => by
    rw [succ_nsmul, ← add_assoc]
    obtain ⟨a, b⟩ := build_step hd1 ((0 : ι → ZMod 6) + k • e i) i
    rw [a, step_of _ _ b]
    ring
  rw [sum_congr rfl fun k _ => t k, sum_add_distrib, sum_range_sub (fun k => g d ((0 : ι → ZMod 6) + k • e i)),
    turn_zero]
  simp

/-- **Proposition 13a, sufficiency.** -/
theorem sufficient (hd1 : ∀ i, |d i| ≤ 1) (hn : need ((∑ i, d i : ℤ) : ZMod 6) ≤ #{i | d i = 0}) :
    Small (build d) ∧ Unanimous (build d) ∧ Degrees (build d) d :=
  ⟨build_small hd1, build_unanimous hn, build_degrees hd1⟩

/-- **Proposition 13a (which degrees occur).** -/
theorem degrees_iff (d : ι → ℤ) :
    (∃ F : (ι → ZMod 6) → ZMod 6, Small F ∧ Unanimous F ∧ Degrees F d) ↔
      (∀ i, |d i| ≤ 1) ∧ need ((∑ i, d i : ℤ) : ZMod 6) ≤ #{i | d i = 0} :=
  ⟨fun ⟨_, hF, hU, hd⟩ => necessary hF hU hd, fun ⟨h1, h2⟩ => ⟨build d, sufficient h1 h2⟩⟩

/-! ### Five voters, and equal degrees -/

lemma need_val (D : ℤ) : (need (D : ZMod 6) : ℤ) =
    if D % 6 = 1 then 0 else if D % 6 = 4 then 3 else if D % 6 = 3 ∨ D % 6 = 5 then 4 else 5 := by
  rw [show (D : ZMod 6) = ((D % 6 : ℤ) : ZMod 6) from (ZMod.intCast_mod D 6).symm]
  have : D % 6 = 0 ∨ D % 6 = 1 ∨ D % 6 = 2 ∨ D % 6 = 3 ∨ D % 6 = 4 ∨ D % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> rw [h] <;> rfl

omit [DecidableEq ι] in
/-- The sum of the degrees is at most the number of voters of nonzero degree. -/
lemma sum_bound (hd1 : ∀ i, |d i| ≤ 1) : |∑ i, d i| + #{i | d i = 0} ≤ Fintype.card ι := by
  have a : ∀ i, |d i| ≤ 1 - (if d i = 0 then 1 else 0) := fun i => by
    split_ifs with h
    · simp [h]
    · simpa using hd1 i
  have b := (abs_sum_le_sum_abs (fun i => d i) univ).trans (sum_le_sum fun i _ => a i)
  rw [sum_sub_distrib, sum_const, card_univ, sum_boole] at b
  simp only [nsmul_eq_mul, mul_one] at b
  linarith

/-- Degrees given on another set of voters, carried over by a bijection. -/
lemma realise {κ : Type*} [DecidableEq κ] [Fintype κ] (σ : ι ≃ κ) (v : κ → ℤ) (hv : ∀ j, |v j| ≤ 1)
    (hn : need ((∑ j, v j : ℤ) : ZMod 6) ≤ #{j | v j = 0}) :
    ∃ F : (ι → ZMod 6) → ZMod 6, Small F ∧ Unanimous F ∧ Degrees F (fun i => v (σ i)) := by
  refine (degrees_iff _).2 ⟨fun i => hv (σ i), ?_⟩
  have a : ∑ i, v (σ i) = ∑ j, v j := Equiv.sum_comp σ v
  have b : #{i | v (σ i) = 0} = #{j | v j = 0} := by
    simp only [card_filter]
    exact Equiv.sum_comp σ (fun j => if v j = 0 then 1 else 0)
  rwa [a, b]

/-- **For five voters the sums of the degrees that occur are 1, 0, −1, −2 and −5.** -/
theorem five_sums (h5 : Fintype.card ι = 5) (D : ℤ) :
    (∃ F : (ι → ZMod 6) → ZMod 6, ∃ d, Small F ∧ Unanimous F ∧ Degrees F d ∧ ∑ i, d i = D) ↔
      D = 1 ∨ D = 0 ∨ D = -1 ∨ D = -2 ∨ D = -5 := by
  constructor
  · rintro ⟨F, d, hF, hU, hd, rfl⟩
    obtain ⟨h1, h2⟩ := necessary hF hU hd
    have b := sum_bound h1
    rw [h5] at b
    have h2' : (need ((∑ i, d i : ℤ) : ZMod 6) : ℤ) ≤ #{i | d i = 0} := by exact_mod_cast h2
    rw [need_val] at h2'
    push_cast at b
    have := le_abs_self (∑ i, d i)
    have := neg_abs_le (∑ i, d i)
    split_ifs at h2' <;> omega
  · let σ := Fintype.equivFinOfCardEq h5
    have go : ∀ v : Fin 5 → ℤ, (∀ j, |v j| ≤ 1) → need ((∑ j, v j : ℤ) : ZMod 6) ≤ #{j | v j = 0} →
        ∑ j, v j = D → ∃ F : (ι → ZMod 6) → ZMod 6, ∃ d, Small F ∧ Unanimous F ∧ Degrees F d ∧ ∑ i, d i = D :=
      fun v hv hn hD => by
        obtain ⟨F, hF⟩ := realise σ v hv hn
        exact ⟨F, _, hF.1, hF.2.1, hF.2.2, (Equiv.sum_comp σ v).trans hD⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact go ![1, 0, 0, 0, 0] (by decide) (by decide) (by decide)
    · exact go ![0, 0, 0, 0, 0] (by decide) (by decide) (by decide)
    · exact go ![-1, 0, 0, 0, 0] (by decide) (by decide) (by decide)
    · exact go ![-1, -1, 0, 0, 0] (by decide) (by decide) (by decide)
    · exact go ![-1, -1, -1, -1, -1] (by decide) (by decide) (by decide)

/-- **A rule in which all voters have the same degree exists exactly when there is one voter or at least five.** -/
theorem equal_degrees :
    (∃ F : (ι → ZMod 6) → ZMod 6, ∃ c, Small F ∧ Unanimous F ∧ Degrees F (fun _ => c)) ↔
      Fintype.card ι = 1 ∨ 5 ≤ Fintype.card ι := by
  constructor
  · rintro ⟨F, c, hF, hU, hd⟩
    obtain ⟨h1, h2⟩ := necessary hF hU hd
    have h2' : (need ((∑ _i : ι, c : ℤ) : ZMod 6) : ℤ) ≤ #{_i : ι | c = 0} := by exact_mod_cast h2
    rw [need_val, sum_const, card_univ, nsmul_eq_mul] at h2'
    have hz : #{_i : ι | c = 0} = if c = 0 then Fintype.card ι else 0 := by
      split_ifs with h <;> simp [h]
    rw [hz] at h2'
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · rw [h0] at h2' ⊢
      simp only [Nat.cast_zero, zero_mul] at h2'
      split_ifs at h2' <;> omega
    · obtain ⟨i⟩ := Fintype.card_pos_iff.1 hpos
      have hc := h1 i
      rw [abs_le] at hc
      have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp only [mul_neg, mul_one, mul_zero] at h2' <;>
        split_ifs at h2' <;> omega
  · rintro (h | h)
    · refine ⟨build fun _ => 1, 1, sufficient (fun _ => le_of_eq (by simp)) ?_⟩
      simp [h]
      decide
    · refine ⟨build fun _ => 0, 0, sufficient (fun _ => by simp) ?_⟩
      simp only [sum_const_zero, Int.cast_zero]
      rw [show need 0 = 5 from rfl]
      simpa using h

omit [DecidableEq ι] in
/-- The rule built for equal degrees treats all voters alike. -/
theorem build_symm (c : ℤ) (σ : Equiv.Perm ι) (x : ι → ZMod 6) :
    build (fun _ => c) (fun i => x (σ i)) = build (fun _ => c) x := by
  have hs : ∀ a : ZMod 6, ∑ i ∈ zeros (fun _ : ι => c), (δ (x (σ i) - a) : ℤ) =
      ∑ i ∈ zeros (fun _ : ι => c), (δ (x i - a) : ℤ) :=
    fun a => sum_equiv σ (fun i => by simp only [zeros, mem_filter, mem_univ, true_and]) (fun i _ => rfl)
  unfold build g
  simp only [hs]
  rw [Equiv.sum_comp σ (fun i => ((c : ℤ) : ZMod 6) * x i)]

end DegreeVectors
