/-
  A resting lottery for the line: *Where the Fixed Point Goes*
  (`notes/loops/where-the-fixed-point-goes.md`, Section 5b).

  A `Share` on X gives every subset a number, non-negative, 1 for the whole and
  additive for two disjoint sets: a lottery that has to add up over finitely
  many pieces only.

  * `push`: a share goes forward along any map.
  * `residue`: a share on the whole numbers that the shift leaves in place
    gives every residue class mod m the number 1/m; `point_null`: it gives every
    single number 0.
  * `exists_top`: there is one, and it gives the numbers from 0 on the share 1;
    `exists_bottom`: there is one that gives them the share 0.
  * `no_fixed_end`: no ultrafilter on the whole numbers, a share with the values
    0 and 1 only, is left in place by the shift.
  * `no_share`: two motions α, β and disjoint sets A, A', B, B' such that α
    carries A' onto the complement of A, and β carries B' onto the complement
    of B, leave no share in place.

  The existence uses the axiom of choice, through an ultrafilter.
  Not here: that some form of choice is needed; which sets have the same value
  under all such shares; the theorem for any family of maps (all cited or by
  hand in the note).
-/
module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace LineLottery

structure Share (X : Type*) where
  val : Set X → ℝ
  nonneg : ∀ A, 0 ≤ val A
  univ : val Set.univ = 1
  add : ∀ A B, Disjoint A B → val (A ∪ B) = val A + val B

namespace Share

variable {X Y : Type*}

/-- The share of the points that f sends into a set. -/
def push (μ : Share X) (f : X → Y) : Share Y where
  val A := μ.val (f ⁻¹' A)
  nonneg _ := μ.nonneg _
  univ := by simpa using μ.univ
  add A B h := by rw [Set.preimage_union]; exact μ.add _ _ (h.preimage f)

theorem empty (μ : Share X) : μ.val ∅ = 0 := by
  have := μ.add ∅ ∅ (by simp)
  simp only [Set.union_self] at this
  linarith

theorem mono (μ : Share X) {A B : Set X} (h : A ⊆ B) : μ.val A ≤ μ.val B := by
  have := μ.add A (B \ A) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel h] at this
  linarith [μ.nonneg (B \ A)]

theorem compl (μ : Share X) (A : Set X) : μ.val A + μ.val Aᶜ = 1 := by
  rw [← μ.add _ _ disjoint_compl_right, Set.union_compl_self, μ.univ]

theorem finset (μ : Share X) [DecidableEq X] (s : Finset X) :
    μ.val (s : Set X) = ∑ x ∈ s, μ.val {x} := by
  induction s using Finset.induction_on with
  | empty => simpa using μ.empty
  | insert a s ha ih =>
    rw [sum_insert ha, ← ih, ← μ.add _ _ (by simpa using ha)]
    congr 1
    push_cast
    rfl

end Share

/-- The shift leaves μ in place. -/
def Rests (μ : Share ℤ) : Prop := ∀ A, μ.val {x | x + 1 ∈ A} = μ.val A

theorem residue {μ : Share ℤ} (h : Rests μ) (m : ℕ) [NeZero m] (r : ZMod m) :
    μ.val {x | (x : ZMod m) = r} = 1 / m := by
  set ν := μ.push (fun x : ℤ => (x : ZMod m)) with hν
  have hs : ∀ r, ν.val {r + 1} = ν.val {r} := by
    intro r
    change μ.val {x : ℤ | (x : ZMod m) = r + 1} = μ.val {x : ℤ | (x : ZMod m) = r}
    rw [← h {x : ℤ | (x : ZMod m) = r + 1}]
    congr 1
    ext x
    simp
  have hc : ∀ n : ℕ, ν.val {(n : ZMod m)} = ν.val {0} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hs, ih]
  have hc' : ∀ r : ZMod m, ν.val {r} = ν.val {0} := fun r => by
    rw [← ZMod.natCast_zmod_val r, hc]
  have h1 := ν.finset univ
  rw [coe_univ, ν.univ, sum_congr rfl fun r _ => hc' r, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul] at h1
  change ν.val {r} = 1 / m
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [hc', eq_div_iff hm, mul_comm]
  exact h1.symm

theorem point_null {μ : Share ℤ} (h : Rests μ) (x : ℤ) : μ.val {x} = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (μ.nonneg _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 := residue h (n + 1) (x : ZMod (n + 1))
  have h2 : μ.val {x} ≤ μ.val {y : ℤ | (y : ZMod (n + 1)) = x} :=
    μ.mono (by rintro y rfl; rfl)
  push_cast at h1
  linarith

/-! ### Existence -/

open Classical in
/-- The share of A among 0, 1, …, N. -/
noncomputable def avg (N : ℕ) (A : Set ℤ) : ℝ :=
  (∑ k ∈ range (N + 1), if (k : ℤ) ∈ A then (1 : ℝ) else 0) / (N + 1)

theorem avg_mem (N : ℕ) (A : Set ℤ) : avg N A ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hN : (0 : ℝ) < N + 1 := by positivity
  refine ⟨div_nonneg (sum_nonneg fun k _ => by split_ifs <;> norm_num) hN.le, ?_⟩
  rw [avg, div_le_one hN]
  calc _ ≤ ∑ k ∈ range (N + 1), (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
    _ = N + 1 := by simp

theorem exists_lim (A : Set ℤ) :
    ∃ l, Tendsto (fun N => avg N A) (hyperfilter ℕ : Filter ℕ) (𝓝 l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun N => avg N A)
    (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun N => avg_mem N A))
  exact ⟨l, hl⟩

theorem exists_top : ∃ μ : Share ℤ, Rests μ ∧ μ.val {x | 0 ≤ x} = 1 := by
  classical
  choose L hL using exists_lim
  have hone : ∀ A : Set ℤ, (∀ k : ℕ, (k : ℤ) ∈ A) → L A = 1 := by
    intro A hA
    refine tendsto_nhds_unique (hL A) (tendsto_const_nhds.congr fun N => ?_)
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    simp [avg, hA, this]
  refine ⟨⟨L, fun A => ge_of_tendsto' (hL A) fun N => (avg_mem N A).1,
    hone _ fun _ => Set.mem_univ _, fun A B hAB => ?_⟩, fun A => ?_, hone _ fun k => by simp⟩
  · refine tendsto_nhds_unique (hL _) (((hL A).add (hL B)).congr fun N => ?_)
    rw [avg, avg, avg, ← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases ha : (k : ℤ) ∈ A
    · have : (k : ℤ) ∉ B := Set.disjoint_left.1 hAB ha
      simp [ha, this]
    · simp [ha]
  · change L {x | x + 1 ∈ A} = L A
    have hd : Tendsto (fun N => avg N {x | x + 1 ∈ A} - avg N A) (hyperfilter ℕ : Filter ℕ)
        (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
          (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
      refine squeeze_zero_norm (fun N => ?_) h0
      have hN : (0 : ℝ) < N + 1 := by positivity
      have e : avg N {x | x + 1 ∈ A} - avg N A =
          ((if ((N + 1 : ℕ) : ℤ) ∈ A then (1 : ℝ) else 0) -
            if ((0 : ℕ) : ℤ) ∈ A then 1 else 0) / (N + 1) := by
        rw [avg, avg, ← sub_div, ← sum_sub_distrib,
          ← sum_range_sub (fun k : ℕ => if (k : ℤ) ∈ A then (1 : ℝ) else 0) (N + 1)]
        simp
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hN]
      refine div_le_div_of_nonneg_right ?_ hN.le
      split_ifs <;> simp
    have := tendsto_nhds_unique hd ((hL _).sub (hL _))
    linarith

theorem exists_bottom : ∃ μ : Share ℤ, Rests μ ∧ μ.val {x | 0 ≤ x} = 0 := by
  obtain ⟨μ, h, h1⟩ := exists_top
  refine ⟨μ.push fun x => -x, fun A => ?_, ?_⟩
  · change μ.val {x : ℤ | -x + 1 ∈ A} = μ.val {x : ℤ | -x ∈ A}
    rw [← h {x : ℤ | -x + 1 ∈ A}]
    congr 1
    ext x
    simp
  · change μ.val {x : ℤ | 0 ≤ -x} = 0
    have h2 := μ.compl {x : ℤ | 0 ≤ x}
    have h3 : μ.val {x : ℤ | 0 ≤ -x} ≤ μ.val ({x : ℤ | 0 ≤ x}ᶜ ∪ {0}) :=
      μ.mono fun x hx => by
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
          Set.mem_singleton_iff] at hx ⊢
        omega
    rw [μ.add _ _ (by simp), point_null h] at h3
    linarith [μ.nonneg {x : ℤ | 0 ≤ -x}]

/-! ### Ends, and two motions -/

theorem no_fixed_end (U : Ultrafilter ℤ) : U.map (fun x => x + 1) ≠ U := by
  intro h
  have key : ∀ A : Set ℤ, A ∈ U ↔ {x | x + 1 ∈ A} ∈ U := fun A => by
    conv_lhs => rw [← h]
    exact Ultrafilter.mem_map
  have e : {x : ℤ | x + 1 ∈ {x : ℤ | Even x}} = {x : ℤ | Even x}ᶜ := by
    ext x
    simp
  have := key {x | Even x}
  rw [e, Ultrafilter.compl_mem_iff_notMem] at this
  tauto

theorem no_share {X : Type*} (α β : Equiv.Perm X) {A A' B B' : Set X} (hA : Disjoint A A')
    (hB : Disjoint B B') (hAB : Disjoint (A ∪ A') (B ∪ B')) (hα : α '' A' = Aᶜ)
    (hβ : β '' B' = Bᶜ) :
    ¬ ∃ μ : Share X, (∀ S, μ.val (α '' S) = μ.val S) ∧ ∀ S, μ.val (β '' S) = μ.val S := by
  rintro ⟨μ, h1, h2⟩
  have e1 := μ.compl A
  have e2 := μ.compl B
  rw [← hα, h1] at e1
  rw [← hβ, h2] at e2
  have e3 := μ.mono (Set.subset_univ ((A ∪ A') ∪ (B ∪ B')))
  rw [μ.add _ _ hAB, μ.add _ _ hA, μ.add _ _ hB, μ.univ] at e3
  linarith

end LineLottery
