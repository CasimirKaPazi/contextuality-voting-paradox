/-
  Bounds in place of sums, and their covers: *More than Loops* (`notes/loops/more-than-loops.md`,
  Section 8d), Proposition 15 and Proposition 16 (a), (b).

  A claim `k` asks that a combination `∑ e, M k e * x e` of the heights is at least `c k`. A
  *one-sided total* (`Total M y`) gives the claims weights that are not negative and in which
  every variable cancels; its value is `∑ k, y k * c k`.

  * `heights_iff`: **Proposition 15**, both directions. Heights that meet all claims, those in
    `str` strictly, exist exactly when every one-sided total has a value of at most zero, and
    below zero if a strict claim has positive weight in it. Motzkin's form of Farkas' lemma,
    from Tucker's key lemma in `Consent.Farkas`.
  * `size_iff`, `size_attained`: **Proposition 16 (a)**. With all claims lowered by t there are
    heights exactly when no one-sided total with weights that add up to one has a value above t.
    If there is such a total, the least t is the largest value, and both are attained.
  * Claims between two variables: `k` asks that `src k` stands above `tgt k` by at least `c k`.
    `Walk` is a chain of claims that runs one way. `split`: a chain with at least as many claims as
    there are variables contains a closed one of at most that length. `chain_iff`: heights exist
    exactly when round every closed chain the claimed steps add up to at most zero; the height
    of a variable is the largest sum of the steps along a chain that starts at it.
    `mean_iff`, `mean_attained`: with the claims lowered by t the same with the mean step at
    most t, and the largest mean is attained.
  * `cover_heights`: **Proposition 16 (b)**. A cover has finitely many copies of every variable, and
    every claim can be lifted to end at any copy of its lower variable. There are heights on
    the cover exactly when there are heights below, with strict claims too: the height below is
    the largest of the copies. `cover_size`: so the size is the same. `turns`: the chain run j
    times.
  * `unrolled`: with infinitely many turns this fails. On the line that covers a closed chain
    there are always heights.
-/
module

public import Mathlib
public import Consent.Farkas
public import Loops.MoreThanLoops
public import Loops.MissedContexts

@[expose] public section

open Finset

namespace BoundsCovers

/-! ### The test: Proposition 15 -/

section Test

variable {N E : Type*} [Fintype N] [Fintype E]

/-- Weights on the claims, not negative, in which every variable cancels. -/
def Total (M : N → E → ℝ) (y : N → ℝ) : Prop := (∀ k, 0 ≤ y k) ∧ ∀ e, ∑ k, y k * M k e = 0

/-- The claims as vectors, with one more for the scale. -/
def vec (M : N → E → ℝ) (c : N → ℝ) : Option N → (E → ℝ) × ℝ
  | none => (0, 1)
  | some k => (M k, -c k)

omit [Fintype E] in
lemma relation {M : N → E → ℝ} {c : N → ℝ} {x : Option N → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : ∑ j, x j • vec M c j = 0) :
    Total M (fun k => x (some k)) ∧ ∑ k, x (some k) * c k = x none := by
  rw [Fintype.sum_option] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [vec, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum,
    Prod.snd_sum, smul_zero, zero_add, smul_eq_mul, mul_one, mul_neg, sum_neg_distrib,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨⟨fun k => hx _, fun e => ?_⟩, by linarith⟩
  have := congrFun h1 e
  simpa [Finset.sum_apply] using this

/-- **Proposition 15.** -/
theorem heights_iff (M : N → E → ℝ) (c : N → ℝ) (str : Finset N) :
    (∃ x : E → ℝ, ∀ k, c k ≤ ∑ e, M k e * x e ∧ (k ∈ str → c k < ∑ e, M k e * x e)) ↔
      ∀ y, Total M y → ∑ k, y k * c k ≤ 0 ∧ ∀ k ∈ str, 0 < y k → ∑ k, y k * c k < 0 := by
  classical
  constructor
  · rintro ⟨x, hx⟩ y ⟨hy, hM⟩
    exact ⟨MoreThanLoops.bounds_total M c x y hy hM fun k => (hx k).1, fun k hk hyk =>
      MoreThanLoops.bounds_total_strict M c x y hy hM (fun k => (hx k).1) k hyk ((hx k).2 hk)⟩
  · intro h
    have key : ∀ j : Option N, ∃ Y : Module.Dual ℝ ((E → ℝ) × ℝ), (∀ i, 0 ≤ Y (vec M c i)) ∧
        ((j = none ∨ ∃ k ∈ str, j = some k) → 0 < Y (vec M c j)) := by
      intro j
      obtain ⟨x, Y, hx, hrel, hYj, hpos⟩ := Farkas.tucker_key (K := ℝ) (vec M c) j
      refine ⟨Y, hYj, fun hj => ?_⟩
      obtain ⟨hT, hval⟩ := relation (fun j => hx j) hrel
      have h0 := h _ hT
      rw [hval] at h0
      have hn : x none = 0 := le_antisymm h0.1 (hx none)
      have hxj : x j = 0 := by
        rcases hj with rfl | ⟨k, hk, rfl⟩
        · exact hn
        · by_contra hne
          have := h0.2 k hk (lt_of_le_of_ne (hx _) (Ne.symm hne))
          linarith
      rwa [hxj, zero_add] at hpos
    choose Y hY hYpos using key
    let Z : Module.Dual ℝ ((E → ℝ) × ℝ) := ∑ j, Y j
    have hZ : ∀ i, Z (vec M c i) = ∑ j, Y j (vec M c i) := fun i => by
      simp [Z, LinearMap.sum_apply]
    have hZ0 : ∀ i, 0 ≤ Z (vec M c i) := fun i => by
      rw [hZ]; exact sum_nonneg fun j _ => hY j i
    have hZp : ∀ i, (i = none ∨ ∃ k ∈ str, i = some k) → 0 < Z (vec M c i) := fun i hi => by
      rw [hZ]; exact sum_pos' (fun j _ => hY j i) ⟨i, mem_univ _, hYpos i hi⟩
    have ht : 0 < Z (0, 1) := hZp none (Or.inl rfl)
    have dec : ∀ k, Z (vec M c (some k)) =
        ∑ e, M k e * Z (Pi.single e 1, 0) - c k * Z (0, 1) := fun k => by
      have e1 : vec M c (some k) =
          ∑ e, M k e • ((Pi.single e 1, 0) : (E → ℝ) × ℝ) + (-c k) • ((0, 1) : (E → ℝ) × ℝ) := by
        refine Prod.ext ?_ ?_
        · funext e
          simp [vec, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [vec, Prod.snd_sum]
      rw [e1, map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul]
      ring
    have val : ∀ k, ∑ e, M k e * (Z (Pi.single e 1, 0) / Z (0, 1)) =
        c k + Z (vec M c (some k)) / Z (0, 1) := fun k => by
      rw [dec]
      simp_rw [← mul_div_assoc]
      rw [← sum_div]
      field_simp
      ring
    refine ⟨fun e => Z (Pi.single e 1, 0) / Z (0, 1), fun k => ⟨?_, fun hk => ?_⟩⟩
    · rw [val]
      have := div_nonneg (hZ0 (some k)) ht.le
      linarith
    · rw [val]
      have := div_pos (hZp (some k) (Or.inr ⟨k, hk, rfl⟩)) ht
      linarith

/-- **Proposition 16 (a)**: how far the claims have to be lowered. -/
theorem size_iff (M : N → E → ℝ) (c : N → ℝ) (t : ℝ) :
    (∃ x : E → ℝ, ∀ k, c k - t ≤ ∑ e, M k e * x e) ↔
      ∀ y, Total M y → ∑ k, y k = 1 → ∑ k, y k * c k ≤ t := by
  have h0 := heights_iff M (fun k => c k - t) ∅
  simp only [notMem_empty, false_imp_iff, implies_true, and_true] at h0
  rw [h0]
  have e : ∀ y : N → ℝ, ∑ k, y k * (c k - t) = ∑ k, y k * c k - (∑ k, y k) * t := fun y => by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sum_mul]
  constructor
  · intro h y hy h1
    have := h y hy
    rw [e, h1] at this
    linarith
  · intro h y hy
    rw [e]
    rcases (sum_nonneg fun k _ => hy.1 k : 0 ≤ ∑ k, y k).eq_or_lt with hs | hs
    · have : ∀ k, y k = 0 := fun k =>
        (sum_eq_zero_iff_of_nonneg fun k _ => hy.1 k).1 hs.symm k (mem_univ k)
      simp [this]
    · have h2 := h (fun k => y k / ∑ k, y k) ⟨fun k => div_nonneg (hy.1 k) hs.le, fun e => by
        simp_rw [div_mul_eq_mul_div]
        rw [← sum_div, hy.2 e, zero_div]⟩ (by rw [← sum_div, div_self hs.ne'])
      simp_rw [div_mul_eq_mul_div] at h2
      rw [← sum_div, div_le_iff₀ hs] at h2
      linarith

/-- **Proposition 16 (a)**: the least amount is the largest value of a one-sided total whose
weights add up to one. -/
theorem size_attained (M : N → E → ℝ) (c : N → ℝ) (hex : ∃ y, Total M y ∧ ∑ k, y k = 1) :
    ∃ y, Total M y ∧ ∑ k, y k = 1 ∧
      (∀ y', Total M y' → ∑ k, y' k = 1 → ∑ k, y' k * c k ≤ ∑ k, y k * c k) ∧
      IsLeast {t | ∃ x : E → ℝ, ∀ k, c k - t ≤ ∑ e, M k e * x e} (∑ k, y k * c k) := by
  have hcl : IsClosed {y : N → ℝ | ∀ e, ∑ k, y k * M k e = 0} := by
    have h : {y : N → ℝ | ∀ e, ∑ k, y k * M k e = 0} =
        ⋂ e, {y : N → ℝ | ∑ k, y k * M k e = 0} := by ext; simp
    rw [h]
    exact isClosed_iInter fun e => isClosed_eq (by fun_prop) (by fun_prop)
  have hco := (MissedContexts.isCompact_Lot (X := N)).inter_right hcl
  obtain ⟨y₀, hy₀, h1⟩ := hex
  obtain ⟨y, hy, hmax⟩ := hco.exists_isMaxOn ⟨y₀, ⟨hy₀.1, h1⟩, hy₀.2⟩
    (f := fun y => ∑ k, y k * c k) (by fun_prop)
  have hmax' : ∀ y', Total M y' → ∑ k, y' k = 1 → ∑ k, y' k * c k ≤ ∑ k, y k * c k :=
    fun y' hy' h1' => isMaxOn_iff.1 hmax y' ⟨⟨hy'.1, h1'⟩, hy'.2⟩
  exact ⟨y, ⟨hy.1.1, hy.2⟩, hy.1.2, hmax', (size_iff M c _).2 hmax', fun t ht =>
    (size_iff M c t).1 ht y ⟨hy.1.1, hy.2⟩ hy.1.2⟩

end Test

/-! ### Claims between two variables -/

section Chains

variable {N E : Type*} {src tgt : N → E}

/-- A chain of claims that runs one way from `x` to `y`. -/
def Walk (src tgt : N → E) : E → List N → E → Prop
  | x, [], y => x = y
  | x, k :: l, y => src k = x ∧ Walk src tgt (tgt k) l y

lemma walk_append {x y : E} {l l' : List N} :
    Walk src tgt x (l ++ l') y ↔ ∃ z, Walk src tgt x l z ∧ Walk src tgt z l' y := by
  induction l generalizing x with
  | nil => simp [Walk]
  | cons k l ih => simp [Walk, ih, and_assoc]

lemma walk_end {x y z : E} {l : List N} (h : Walk src tgt x l y) (h' : Walk src tgt x l z) :
    y = z := by
  induction l generalizing x with
  | nil => exact h.symm.trans h'
  | cons k l ih => exact ih h.2 h'.2

/-- A chain with at least as many claims as there are variables contains a closed one. -/
lemma split [Fintype E] {x y : E} {l : List N} (h : Walk src tgt x l y)
    (hl : Fintype.card E ≤ l.length) :
    ∃ l₁ l₂ l₃ z, l = l₁ ++ l₂ ++ l₃ ∧ l₂ ≠ [] ∧ l₂.length ≤ Fintype.card E ∧
      Walk src tgt x l₁ z ∧ Walk src tgt z l₂ z ∧ Walk src tgt z l₃ y := by
  have hz : ∀ i : Fin (Fintype.card E + 1),
      ∃ z, Walk src tgt x (l.take i) z ∧ Walk src tgt z (l.drop i) y := fun i => by
    rw [← walk_append, List.take_append_drop]; exact h
  choose z h1 h2 using hz
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt z (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hi := i.2
  have hj := j.2
  have hlt' : (i : ℕ) < j := hlt
  have e1 : l.take j = l.take i ++ (l.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (l.take j)]
    rw [List.take_take, min_eq_left hlt'.le]
  have hm := h1 j
  rw [e1, walk_append] at hm
  obtain ⟨w, hw1, hw2⟩ := hm
  have hw := walk_end hw1 (h1 i)
  subst hw
  refine ⟨l.take i, (l.take j).drop i, l.drop j, z i, ?_, ?_, ?_, h1 i, ?_, ?_⟩
  · rw [← e1, List.take_append_drop]
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · simp; omega
  · rw [he]; rw [he] at hw2; exact hw2
  · rw [he]; exact h2 j

/-- Heights that meet the claims fall along a chain by at least the sum of the steps. -/
lemma walk_le {c : N → ℝ} {h : E → ℝ} (hh : ∀ k, c k ≤ h (src k) - h (tgt k)) {x y : E}
    {l : List N} (hw : Walk src tgt x l y) : (l.map c).sum ≤ h x - h y := by
  induction l generalizing x with
  | nil => cases hw; simp
  | cons k l ih =>
    obtain ⟨rfl, hw⟩ := hw
    have := ih hw
    have := hh k
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- If no closed chain has a positive sum, the sums along chains are bounded. -/
lemma walk_bound [Fintype N] [Fintype E] {c : N → ℝ}
    (hc : ∀ x l, Walk src tgt x l x → (l.map c).sum ≤ 0) {x y : E} {l : List N}
    (hw : Walk src tgt x l y) : (l.map c).sum ≤ Fintype.card E * ∑ k, |c k| := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    have hB : 0 ≤ ∑ k, |c k| := sum_nonneg fun _ _ => abs_nonneg _
    by_cases hl : Fintype.card E ≤ l.length
    · obtain ⟨l₁, l₂, l₃, z, rfl, hne, -, w1, w2, w3⟩ := split hw hl
      have h1 := ih (l₁ ++ l₃).length (by
        have := List.length_pos_iff.2 hne
        simp only [List.length_append] at hn ⊢
        omega) (walk_append.2 ⟨z, w1, w3⟩) rfl
      have h2 := hc z l₂ w2
      simp only [List.map_append, List.sum_append] at h1 ⊢
      linarith
    · have h1 : (l.map c).sum ≤ l.length * ∑ k, |c k| := by
        clear hw hn ih hl
        induction l with
        | nil => simp
        | cons k l ih =>
          have h2 : c k ≤ ∑ k, |c k| := (le_abs_self _).trans
            (single_le_sum (f := fun k => |c k|) (fun _ _ => abs_nonneg _) (mem_univ k))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          push_cast
          linarith
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB)
      exact_mod_cast (not_le.1 hl).le

/-- **Proposition 15 for claims between two variables.** -/
theorem chain_iff [Fintype N] [Fintype E] (c : N → ℝ) :
    (∃ h : E → ℝ, ∀ k, c k ≤ h (src k) - h (tgt k)) ↔
      ∀ x l, Walk src tgt x l x → (l.map c).sum ≤ 0 := by
  constructor
  · rintro ⟨h, hh⟩ x l hw
    have := walk_le hh hw
    linarith
  · intro hc
    let W : E → Set ℝ := fun x => {s | ∃ y l, Walk src tgt x l y ∧ (l.map c).sum = s}
    have hb : ∀ x, BddAbove (W x) := fun x =>
      ⟨Fintype.card E * ∑ k, |c k|, fun s ⟨y, l, hw, hs⟩ => hs ▸ walk_bound hc hw⟩
    have hne : ∀ x, (W x).Nonempty := fun x => ⟨0, x, [], rfl, by simp⟩
    refine ⟨fun x => sSup (W x), fun k => ?_⟩
    have : sSup (W (tgt k)) ≤ sSup (W (src k)) - c k := by
      refine csSup_le (hne _) ?_
      rintro s ⟨y, l, hw, rfl⟩
      have : c k + (l.map c).sum ≤ sSup (W (src k)) :=
        le_csSup (hb _) ⟨y, k :: l, ⟨rfl, hw⟩, by simp⟩
      linarith
    linarith

lemma sum_lower (c : N → ℝ) (t : ℝ) (l : List N) :
    (l.map fun k => c k - t).sum = (l.map c).sum - l.length * t := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    push_cast; ring

/-- **Proposition 16 (a) for claims between two variables**: the size is measured by the mean
step round closed chains. -/
theorem mean_iff [Fintype N] [Fintype E] (c : N → ℝ) (t : ℝ) :
    (∃ h : E → ℝ, ∀ k, c k - t ≤ h (src k) - h (tgt k)) ↔
      ∀ x l, l ≠ [] → Walk src tgt x l x → (l.map c).sum / l.length ≤ t := by
  rw [chain_iff]
  refine forall_congr' fun x => forall_congr' fun l => ?_
  rw [sum_lower]
  constructor
  · intro h hl hw
    have h0 : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
    rw [div_le_iff₀ h0]
    linarith [h hw]
  · intro h hw
    by_cases hl : l = []
    · subst hl; simp
    · have h0 : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
      have := h hl hw
      rw [div_le_iff₀ h0] at this
      linarith

/-- The largest mean is attained, so it is the least amount by which the claims have to be
lowered. -/
theorem mean_attained [Fintype N] [Fintype E] (c : N → ℝ)
    (hex : ∃ x l, l ≠ [] ∧ Walk src tgt x l x) :
    ∃ x l, l ≠ [] ∧ Walk src tgt x l x ∧
      IsLeast {t | ∃ h : E → ℝ, ∀ k, c k - t ≤ h (src k) - h (tgt k)}
        ((l.map c).sum / l.length) := by
  let F : Set (List N) := {l | l.length ≤ Fintype.card E ∧ l ≠ [] ∧ ∃ x, Walk src tgt x l x}
  have hF : F.Finite := (List.finite_length_le N (Fintype.card E)).subset fun l hl => hl.1
  have hne : F.Nonempty := by
    obtain ⟨x, l, hl, hw⟩ := hex
    by_cases h : l.length ≤ Fintype.card E
    · exact ⟨l, h, hl, x, hw⟩
    · obtain ⟨-, l₂, -, z, -, h1, h2, -, h3, -⟩ := split hw (not_le.1 h).le
      exact ⟨l₂, h2, h1, z, h3⟩
  obtain ⟨l, ⟨-, hl, x, hw⟩, hmax⟩ :=
    Set.exists_max_image F (fun l => (l.map c).sum / l.length) hF hne
  refine ⟨x, l, hl, hw, (mean_iff c _).2 ?_, fun t ht => (mean_iff c t).1 ht x l hl hw⟩
  set μ := (l.map c).sum / l.length
  have key : ∀ n, ∀ l' : List N, l'.length = n → ∀ z, Walk src tgt z l' z →
      (l'.map c).sum ≤ μ * l'.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l' hn z hz
      have short : ∀ l' : List N, l'.length ≤ Fintype.card E → l' ≠ [] → ∀ z,
          Walk src tgt z l' z → (l'.map c).sum ≤ μ * l'.length := fun l' h1 h2 z h3 => by
        have h0 : (0 : ℝ) < l'.length := by exact_mod_cast List.length_pos_iff.2 h2
        exact (div_le_iff₀ h0).1 (hmax l' ⟨h1, h2, z, h3⟩)
      by_cases h0 : l' = []
      · subst h0; simp
      by_cases h : l'.length ≤ Fintype.card E
      · exact short l' h h0 z hz
      · obtain ⟨l₁, l₂, l₃, w, rfl, h1, h2, w1, w2, w3⟩ := split hz (not_le.1 h).le
        have a := short l₂ h2 h1 w w2
        have b := ih (l₁ ++ l₃).length (by
          have := List.length_pos_iff.2 h1
          simp only [List.length_append] at hn ⊢
          omega) (l₁ ++ l₃) rfl z (walk_append.2 ⟨w, w1, w3⟩)
        simp only [List.map_append, List.sum_append, List.length_append] at b ⊢
        push_cast at b ⊢
        linarith
  intro z l' hl' hz
  have h0 : (0 : ℝ) < l'.length := by exact_mod_cast List.length_pos_iff.2 hl'
  exact (div_le_iff₀ h0).2 (key _ l' rfl z hz)

end Chains

/-! ### Covers: Proposition 16 (b) -/

section Covers

variable {N E N' E' : Type*} [Fintype E'] {src tgt : N → E} {src' tgt' : N' → E'}

/-- **Proposition 16 (b).** On a cover with finitely many copies of every variable there are
heights exactly when there are heights below. -/
theorem cover_heights (π : E' → E) (κ : N' → N) (hπ : Function.Surjective π)
    (hs : ∀ k, π (src' k) = src (κ k)) (ht : ∀ k, π (tgt' k) = tgt (κ k))
    (lift : ∀ k x, π x = tgt k → ∃ k', κ k' = k ∧ tgt' k' = x) (c : N → ℝ) (str : Set N) :
    (∃ h : E → ℝ, ∀ k, c k ≤ h (src k) - h (tgt k) ∧ (k ∈ str → c k < h (src k) - h (tgt k))) ↔
      ∃ h : E' → ℝ, ∀ k, c (κ k) ≤ h (src' k) - h (tgt' k) ∧
        (κ k ∈ str → c (κ k) < h (src' k) - h (tgt' k)) := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h ∘ π, fun k => by simpa [hs, ht] using hh (κ k)⟩
  · rintro ⟨h, hh⟩
    have hne : ∀ x, (univ.filter fun x' => π x' = x).Nonempty := fun x => by
      obtain ⟨x', hx'⟩ := hπ x
      exact ⟨x', by simp [hx']⟩
    refine ⟨fun x => (univ.filter fun x' => π x' = x).sup' (hne x) h, fun k => ?_⟩
    obtain ⟨x', hx', he⟩ := exists_mem_eq_sup' (hne (tgt k)) h
    obtain ⟨k', rfl, rfl⟩ := lift k x' (by simpa using hx')
    have hle : h (src' k') ≤ (univ.filter fun x' => π x' = src (κ k')).sup' (hne _) h :=
      le_sup' h (by simp [hs])
    beta_reduce
    rw [he]
    exact ⟨by linarith [(hh k').1], fun hk => by linarith [(hh k').2 hk]⟩

/-- So the claims have to be lowered by the same amount on the cover. -/
theorem cover_size (π : E' → E) (κ : N' → N) (hπ : Function.Surjective π)
    (hs : ∀ k, π (src' k) = src (κ k)) (ht : ∀ k, π (tgt' k) = tgt (κ k))
    (lift : ∀ k x, π x = tgt k → ∃ k', κ k' = k ∧ tgt' k' = x) (c : N → ℝ) (t : ℝ) :
    (∃ h : E → ℝ, ∀ k, c k - t ≤ h (src k) - h (tgt k)) ↔
      ∃ h : E' → ℝ, ∀ k, c (κ k) - t ≤ h (src' k) - h (tgt' k) := by
  simpa using cover_heights π κ hπ hs ht lift (fun k => c k - t) ∅

/-- **Proposition 16 (b)**, a closed chain of n claims run j times. -/
theorem turns (n j : ℕ) [NeZero n] [NeZero j] (c : ZMod n → ℝ) (str : Set (ZMod n)) :
    (∃ h : ZMod n → ℝ, ∀ k, c k ≤ h k - h (k + 1) ∧ (k ∈ str → c k < h k - h (k + 1))) ↔
      ∃ h : ZMod (n * j) → ℝ, ∀ k,
        c (ZMod.castHom (Dvd.intro j rfl) (ZMod n) k) ≤ h k - h (k + 1) ∧
          (ZMod.castHom (Dvd.intro j rfl) (ZMod n) k ∈ str →
            c (ZMod.castHom (Dvd.intro j rfl) (ZMod n) k) < h k - h (k + 1)) := by
  refine cover_heights (src := id) (tgt := fun k => k + 1) (src' := id) (tgt' := fun k => k + 1)
    (ZMod.castHom (Dvd.intro j rfl) (ZMod n)) (ZMod.castHom (Dvd.intro j rfl) (ZMod n))
    (ZMod.castHom_surjective _) (fun _ => rfl) (fun k => by simp) (fun k x hx => ?_) c str
  exact ⟨x - 1, by rw [map_sub, hx, map_one, add_sub_cancel_right], by simp⟩

/-- With infinitely many turns there are always heights. -/
theorem unrolled (n : ℕ) [NeZero n] (c : ZMod n → ℝ) :
    ∃ h : ℤ → ℝ, ∀ k : ℤ, c k < h k - h (k + 1) := by
  refine ⟨fun k => -(∑ x, |c x| + 1) * k, fun k => ?_⟩
  have : c k ≤ ∑ x, |c x| := (le_abs_self _).trans
    (single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) (mem_univ _))
  push_cast
  linarith

end Covers

end BoundsCovers
