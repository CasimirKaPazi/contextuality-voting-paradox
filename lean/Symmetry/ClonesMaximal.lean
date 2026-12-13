/-
  The Lemma on clones and maximal lotteries of *Equality of Voters and
  Alternatives* (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 4),
  for a set X of clones of any size, in terms of the margin matrices.

  Setting. The candidates of p are `Option O`: the outsiders `some u` and the
  candidate x = `none`. The candidates of p′ are `O ⊕ X`: x is replaced by
  the clones X, a nonempty finite set. The margins G of p and G′ of p′ are
  skew-symmetric, and the clones have the margins of x against every
  outsider (`CloneMargins`); among themselves they have the margins H of the
  profile restricted to X. A lottery π is maximal for a margin matrix
  (`IsMaxL`) if πᵀG ≥ 0.

  * `inner_zero`: for skew-symmetric G, πᵀGπ = 0; so a maximal lottery has
    (πᵀG)_a = 0 wherever π_a > 0 (`zero_of_pos`).
  * `lemma_clones`: a lottery π′ on the candidates of p′ is maximal for G′
    exactly when its merge (`merge`, the probabilities of X added up into x)
    is maximal for G and, if the merge gives x positive probability s, its
    division among X (`division`, π′ on X divided by s) is maximal for H.

  For profiles of rankings, in the encoding of `EqualityVA.lean` (a pair of
  clones x and `Fin.last m`, adjacent on every ballot):
  * `margZ_cast`, `margZ_last_left`, `margZ_last_right`: removing the new
    clone keeps every other margin, and the new clone has the margins of x
    against every outsider (`clone_side`, from the adjacency); on the way,
    two members of a ranking come in exactly one order (`pair_total`,
    `pair_antisymm`).
  * `lemma_clones_profile`: the Lemma for such profiles, with the merge
    `mergeL` and the division among the two clones maximal for their margins.

  The hypothesis that π′ is a lottery is needed:
  with s = 0, entries of π′ on X that cancel would leave the merge
  unchanged.
-/

module

public import Mathlib
public import Symmetry.EqualityVA

@[expose] public section

open Finset

namespace ClonesMaximal

/-! ### Maximal lotteries for a margin matrix -/

variable {α : Type*} [Fintype α]

/-- π is a maximal lottery for the margins G. -/
def IsMaxL (G : α → α → ℝ) (π : α → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧ ∀ b, 0 ≤ ∑ a, π a * G a b

/-- Skew-symmetric margins. -/
def Skew (G : α → α → ℝ) : Prop := ∀ a b, G a b = -G b a

/-- πᵀGπ = 0 for skew-symmetric G. -/
lemma inner_zero {G : α → α → ℝ} (hG : Skew G) (π : α → ℝ) :
    ∑ b, π b * ∑ a, π a * G a b = 0 := by
  have h : ∑ b, π b * ∑ a, π a * G a b = -∑ b, π b * ∑ a, π a * G a b := by
    calc ∑ b, π b * ∑ a, π a * G a b = ∑ b, ∑ a, π b * π a * G a b := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ a, ∑ b, π b * π a * G a b := Finset.sum_comm
      _ = ∑ a, ∑ b, -(π a * π b * G b a) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [hG a b]; ring
      _ = -∑ b, π b * ∑ a, π a * G a b := by
          simp only [Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
  linarith

/-- A maximal lottery leaves no margin where it puts weight. -/
lemma zero_of_pos {G : α → α → ℝ} (hG : Skew G) {π : α → ℝ} (h : IsMaxL G π) {a : α}
    (ha : 0 < π a) : ∑ c, π c * G c a = 0 := by
  have hz := inner_zero hG π
  have hnn : ∀ b ∈ (univ : Finset α), 0 ≤ π b * ∑ c, π c * G c b :=
    fun b _ => mul_nonneg (h.1 b) (h.2.2 b)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a (mem_univ a)
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 ha.ne'
  · exact h0

/-! ### Clones -/

variable {O X : Type*} [Fintype O] [Fintype X]

/-- The margins of p′ come from those of p, with the clones X having the
    margins of x against every outsider, and the margins H among
    themselves. -/
structure CloneMargins (G : Option O → Option O → ℝ) (G' : O ⊕ X → O ⊕ X → ℝ)
    (H : X → X → ℝ) : Prop where
  out_out : ∀ u v, G' (.inl u) (.inl v) = G (some u) (some v)
  out_cl : ∀ u k, G' (.inl u) (.inr k) = G (some u) none
  cl_out : ∀ k u, G' (.inr k) (.inl u) = G none (some u)
  cl_cl : ∀ k l, G' (.inr k) (.inr l) = H k l

/-- The merge: the probabilities of the clones added up into x. -/
def merge (π' : O ⊕ X → ℝ) : Option O → ℝ
  | none => ∑ k, π' (.inr k)
  | some u => π' (.inl u)

/-- The division of the share of the clones among them. -/
noncomputable def division (π' : O ⊕ X → ℝ) : X → ℝ :=
  fun k => π' (.inr k) / ∑ l, π' (.inr l)

lemma sum_merge (π' : O ⊕ X → ℝ) : ∑ a, merge π' a = ∑ a, π' a := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [merge]
  ring

/-- The condition at an outsider is the same for π′ and its merge. -/
lemma cond_out {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ}
    (hc : CloneMargins G G' H) (π' : O ⊕ X → ℝ) (u : O) :
    ∑ a, π' a * G' a (.inl u) = ∑ a, merge π' a * G a (some u) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [merge, hc.out_out, hc.cl_out, Finset.sum_mul]
  ring

/-- The condition at a clone: the margin of x in the merge plus the
    clones' own part. -/
lemma cond_cl {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ}
    (hG : Skew G) (hc : CloneMargins G G' H) (π' : O ⊕ X → ℝ) (k : X) :
    ∑ a, π' a * G' a (.inr k) =
      ∑ a, merge π' a * G a none + ∑ l, π' (.inr l) * H l k := by
  have h00 : G none none = 0 := by have := hG none none; linarith
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [merge, hc.out_cl, hc.cl_cl, h00, mul_zero, zero_add]

/-- **The Lemma (clones and maximal lotteries).** A lottery on the candidates
    of p′ is maximal exactly when its merge is maximal for p and, if the merge
    gives x positive probability, its division among the clones is maximal
    for the profile restricted to them. -/
theorem lemma_clones [Nonempty X] {G : Option O → Option O → ℝ} {G' : O ⊕ X → O ⊕ X → ℝ}
    {H : X → X → ℝ} (hG : Skew G) (hH : Skew H) (hc : CloneMargins G G' H)
    {π' : O ⊕ X → ℝ} (hnn : ∀ a, 0 ≤ π' a) :
    IsMaxL G' π' ↔
      IsMaxL G (merge π') ∧ (0 < ∑ k, π' (.inr k) → IsMaxL H (division π')) := by
  set s := ∑ k, π' (.inr k) with hs
  have hs0 : 0 ≤ s := sum_nonneg fun k _ => hnn _
  have hmnn : ∀ a, 0 ≤ merge π' a := fun a => by cases a <;> simp only [merge] <;> first | exact hs0 | exact hnn _
  have hdiv : ∀ k, π' (.inr k) = s * division π' k := fun k => by
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn (.inr l))).mp h0.symm k
        (mem_univ k)
      rw [hz, ← h0, zero_mul]
    · simp only [division, ← hs]
      field_simp
  have hdivH : ∀ k, ∑ l, π' (.inr l) * H l k = s * ∑ l, division π' l * H l k := fun k => by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l _ => by rw [hdiv l]; ring
  have hdsum : 0 < s → ∑ k, division π' k = 1 := fun hpos => by
    simp only [division, ← hs, ← Finset.sum_div]
    exact div_self hpos.ne'
  have hdnn : ∀ k, 0 ≤ division π' k := fun k => div_nonneg (hnn _) hs0
  constructor
  · intro h
    -- the merge is maximal
    have hA : 0 ≤ ∑ a, merge π' a * G a none := by
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · obtain ⟨k⟩ := ‹Nonempty X›
        have := h.2.2 (.inr k)
        rw [cond_cl hG hc, hdivH, ← h0, zero_mul, add_zero] at this
        exact this
      · -- weight the conditions at the clones by π′
        have hw : ∀ k ∈ (univ : Finset X), 0 ≤ π' (.inr k) *
            (∑ a, merge π' a * G a none + ∑ l, π' (.inr l) * H l k) := fun k _ => by
          rw [← cond_cl hG hc]
          exact mul_nonneg (hnn _) (h.2.2 _)
        have hsum := Finset.sum_nonneg hw
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
        rw [inner_zero hH (fun k => π' (.inr k)), add_zero, ← hs] at hsum
        exact nonneg_of_mul_nonneg_right (by linarith) hpos
    have hmax : IsMaxL G (merge π') := ⟨hmnn, by rw [sum_merge]; exact h.2.1, fun b => by
      cases b with
      | none => exact hA
      | some u => rw [← cond_out hc]; exact h.2.2 _⟩
    refine ⟨hmax, fun hpos => ⟨hdnn, hdsum hpos, fun k => ?_⟩⟩
    -- x carries weight, so its margin vanishes, and the clones' part is ≥ 0
    have hx0 : ∑ a, merge π' a * G a none = 0 := zero_of_pos hG hmax (a := none) hpos
    have := h.2.2 (.inr k)
    rw [cond_cl hG hc, hx0, zero_add, hdivH] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hpos
  · rintro ⟨hmax, hd⟩
    refine ⟨hnn, by rw [← sum_merge]; exact hmax.2.1, fun b => ?_⟩
    cases b with
    | inl u => rw [cond_out hc]; exact hmax.2.2 _
    | inr k =>
      rw [cond_cl hG hc]
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · rw [hdivH, ← h0, zero_mul, add_zero]
        exact hmax.2.2 none
      · rw [zero_of_pos hG hmax (a := none) hpos, zero_add, hdivH]
        exact mul_nonneg hs0 ((hd hpos).2.2 k)

/-! ### Profiles of rankings with a pair of clones

  In the encoding of `EqualityVA.lean`: candidates `Fin m`, x cloned with the
  new candidate `Fin.last m`, ballots that keep the two adjacent
  (`IsClone`), and `unclone` merging them. -/

section Profiles

open EqualityVA

/-- Two different members of a list: one of them comes first. -/
lemma pair_total {β : Type*} {a c : β} {l : List β} (ha : a ∈ l) (hc : c ∈ l) (hac : a ≠ c) :
    List.Sublist [a, c] l ∨ List.Sublist [c, a] l := by
  induction l with
  | nil => simp at ha
  | cons d t ih =>
    rcases List.mem_cons.mp ha with had | hat
    · subst had
      have hct : c ∈ t := (List.mem_cons.mp hc).resolve_left (Ne.symm hac)
      exact Or.inl ((List.singleton_sublist.mpr hct).cons_cons a)
    rcases List.mem_cons.mp hc with hcd | hct
    · subst hcd
      exact Or.inr ((List.singleton_sublist.mpr hat).cons_cons c)
    rcases ih hat hct with h | h
    · exact Or.inl (h.cons d)
    · exact Or.inr (h.cons d)

/-- In a list without repetitions, two members do not come in both orders. -/
lemma pair_antisymm {β : Type*} {a c : β} {l : List β} (hl : l.Nodup)
    (h1 : List.Sublist [a, c] l) (h2 : List.Sublist [c, a] l) : a = c := by
  induction l with
  | nil => simp at h1
  | cons d t ih =>
    rw [List.nodup_cons] at hl
    rw [List.sublist_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨r, hr, h1⟩ <;> rcases h2 with h2 | ⟨r', hr', h2⟩
    · exact ih hl.2 h1 h2
    · simp only [List.cons.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact absurd (h1.subset (by simp)) hl.1
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact absurd (h2.subset (by simp)) hl.1
    · simp only [List.cons.injEq] at hr hr'
      exact hr.1.trans hr'.1.symm

variable {m : ℕ}

lemma mem_of_valid {n : ℕ} {b : List (Fin n)} (hb : ValidB b) (z : Fin n) : z ∈ b := by
  classical
  have h : b.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hb.1, hb.2]; simp)
  exact List.mem_toFinset.mp (h ▸ Finset.mem_univ z)

lemma merge_ne_last {x : Fin m} {z : Fin (m + 1)} (hz : z ≠ Fin.last m) :
    Fin.castSucc (EqualityVA.merge x z) = z := by
  have : (z : ℕ) < m := Fin.val_lt_last hz
  simp [EqualityVA.merge, this]

lemma merge_injOn (x : Fin m) {z z' : Fin (m + 1)} (hz : z ≠ Fin.last m)
    (hz' : z' ≠ Fin.last m) (h : EqualityVA.merge x z = EqualityVA.merge x z') : z = z' := by
  rw [← merge_ne_last (x := x) hz, ← merge_ne_last (x := x) hz', h]

lemma unclone_valid {x : Fin m} {b : List (Fin (m + 1))} (hb : ValidB b) :
    ValidB (unclone x b) := by
  refine ⟨(hb.1.filter _).map_on fun z hz z' hz' h => ?_, ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hz hz'
    exact merge_injOn x hz.2 hz'.2 h
  · have he := hb.1.erase_eq_filter (Fin.last m)
    have hl : (b.filter fun y => y ≠ Fin.last m) = b.erase (Fin.last m) := by
      rw [he]; congr 1
    rw [unclone, List.length_map, hl, List.length_erase_of_mem (mem_of_valid hb _), hb.2]
    rfl

lemma validP_unclone {x : Fin m} {p : Multiset (List (Fin (m + 1)))} (hp : ValidP p) :
    ValidP (p.map (unclone x)) := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
  exact unclone_valid (hp c hc)

/-- Merging keeps the order of two candidates other than the new one. -/
lemma sublist_unclone {x : Fin m} {b : List (Fin (m + 1))} (hb : ValidB b) {z₁ z₂ : Fin (m + 1)}
    (h₁ : z₁ ≠ Fin.last m) (h₂ : z₂ ≠ Fin.last m) :
    List.Sublist [z₁, z₂] b ↔ List.Sublist [EqualityVA.merge x z₁, EqualityVA.merge x z₂] (unclone x b) := by
  have fwd : ∀ {w₁ w₂ : Fin (m + 1)}, w₁ ≠ Fin.last m → w₂ ≠ Fin.last m →
      List.Sublist [w₁, w₂] b → List.Sublist [EqualityVA.merge x w₁, EqualityVA.merge x w₂] (unclone x b) := by
    intro w₁ w₂ hw₁ hw₂ h
    have hf := h.filter (fun y => decide (y ≠ Fin.last m))
    simp only [List.filter_cons, hw₁, hw₂, decide_not, List.filter_nil, ne_eq] at hf
    exact hf.map (EqualityVA.merge x)
  refine ⟨fwd h₁ h₂, fun h => ?_⟩
  have hnd := (unclone_valid (x := x) hb).1
  have hne : z₁ ≠ z₂ := by
    rintro rfl
    exact List.nodup_iff_sublist.mp hnd _ h
  rcases pair_total (mem_of_valid hb z₁) (mem_of_valid hb z₂) hne with h' | h'
  · exact h'
  · exact absurd (merge_injOn x h₁ h₂ (pair_antisymm hnd h (fwd h₂ h₁ h'))) hne

lemma pair_append {β : Type*} {l₁ l₂ : List β} {a c : β} (ha : a ∈ l₁) (hc : c ∈ l₂) :
    List.Sublist [a, c] (l₁ ++ l₂) :=
  (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hc)

/-- The new candidate stands where x stands against every outsider. -/
lemma clone_side {x v : Fin m} (hv : v ≠ x) {b : List (Fin (m + 1))} (hb : ValidB b)
    (hc : IsClone x b) :
    (List.Sublist [Fin.last m, Fin.castSucc v] b ↔ List.Sublist [Fin.castSucc x, Fin.castSucc v] b) ∧
    (List.Sublist [Fin.castSucc v, Fin.last m] b ↔ List.Sublist [Fin.castSucc v, Fin.castSucc x] b) := by
  have hz1 : Fin.castSucc v ≠ Fin.castSucc x := fun h => hv (Fin.castSucc_injective _ h)
  have hz2 : Fin.castSucc v ≠ Fin.last m := Fin.castSucc_ne_last v
  -- in both forms the ballot is l₁ ++ [p, q] ++ l₂ with {p, q} the clones
  have key : ∀ (l₁ l₂ : List (Fin (m + 1))) (p q : Fin (m + 1)),
      b = l₁ ++ p :: q :: l₂ → (p = Fin.castSucc x ∧ q = Fin.last m ∨
        p = Fin.last m ∧ q = Fin.castSucc x) →
      (List.Sublist [Fin.last m, Fin.castSucc v] b ↔ List.Sublist [Fin.castSucc x, Fin.castSucc v] b) ∧
      (List.Sublist [Fin.castSucc v, Fin.last m] b ↔ List.Sublist [Fin.castSucc v, Fin.castSucc x] b) := by
    intro l₁ l₂ p q hbe hpq
    have hmem : Fin.castSucc v ∈ l₁ ∨ Fin.castSucc v ∈ l₂ := by
      have := mem_of_valid hb (Fin.castSucc v)
      rw [hbe] at this
      simp only [List.mem_append, List.mem_cons] at this
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hcl : ∀ w, (w = Fin.castSucc x ∨ w = Fin.last m) → w ∈ p :: q :: l₂ ∧ w ∈ l₁ ++ [p, q] := by
      intro w hw
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl <;> simp
    have hb' : b = (l₁ ++ [p, q]) ++ l₂ := by rw [hbe]; simp
    have nd := hb.1
    rcases hmem with h | h
    · -- v before both clones
      have t : ∀ w, (w = Fin.castSucc x ∨ w = Fin.last m) → List.Sublist [Fin.castSucc v, w] b :=
        fun w hw => hbe ▸ pair_append h (hcl w hw).1
      have f : ∀ w, (w = Fin.castSucc x ∨ w = Fin.last m) → ¬ List.Sublist [w, Fin.castSucc v] b :=
        fun w hw h' => by
          have := pair_antisymm nd h' (t w hw)
          rcases hw with rfl | rfl
          · exact hz1 this.symm
          · exact hz2 this.symm
      exact ⟨iff_of_false (f _ (Or.inr rfl)) (f _ (Or.inl rfl)),
        iff_of_true (t _ (Or.inr rfl)) (t _ (Or.inl rfl))⟩
    · -- v after both clones
      have t : ∀ w, (w = Fin.castSucc x ∨ w = Fin.last m) → List.Sublist [w, Fin.castSucc v] b :=
        fun w hw => hb' ▸ pair_append (hcl w hw).2 h
      have f : ∀ w, (w = Fin.castSucc x ∨ w = Fin.last m) → ¬ List.Sublist [Fin.castSucc v, w] b :=
        fun w hw h' => by
          have := pair_antisymm nd h' (t w hw)
          rcases hw with rfl | rfl
          · exact hz1 this
          · exact hz2 this
      exact ⟨iff_of_true (t _ (Or.inr rfl)) (t _ (Or.inl rfl)),
        iff_of_false (f _ (Or.inr rfl)) (f _ (Or.inl rfl))⟩
  obtain ⟨l₁, l₂, h | h⟩ := hc
  · exact key l₁ l₂ _ _ h (Or.inl ⟨rfl, rfl⟩)
  · exact key l₁ l₂ _ _ h (Or.inr ⟨rfl, rfl⟩)

/-- The margin on one ballot. -/
def sgnB {n : ℕ} (u v : Fin n) (b : List (Fin n)) : ℤ :=
  if above b u v then 1 else if above b v u then -1 else 0

lemma margZ_eq {n : ℕ} (p : Multiset (List (Fin n))) (u v : Fin n) :
    margZ p u v = (p.map (sgnB u v)).sum := rfl

lemma sgnB_skew {n : ℕ} {b : List (Fin n)} (hb : b.Nodup) (u v : Fin n) :
    sgnB u v b = -sgnB v u b := by
  unfold sgnB above
  by_cases h1 : List.Sublist [u, v] b <;> by_cases h2 : List.Sublist [v, u] b <;> simp [h1, h2]
  have := pair_antisymm hb h1 h2
  subst this
  exact List.nodup_iff_sublist.mp hb _ h1

lemma margZ_skew {n : ℕ} {p : Multiset (List (Fin n))} (hp : ValidP p) (u v : Fin n) :
    margZ p u v = -margZ p v u := by
  rw [margZ_eq, margZ_eq, ← Multiset.sum_map_neg]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => sgnB_skew (hp b hb).1 u v)

lemma margZ_congr {n n' : ℕ} {p : Multiset (List (Fin n))} {f : List (Fin n) → List (Fin n')}
    {u v : Fin n} {u' v' : Fin n'}
    (h : ∀ b ∈ p, sgnB u v b = sgnB u' v' (f b)) : margZ p u v = margZ (p.map f) u' v' := by
  rw [margZ_eq, margZ_eq, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => h b hb)

variable {x : Fin m} {p : Multiset (List (Fin (m + 1)))}

lemma above_unclone {b : List (Fin (m + 1))} (hb : ValidB b) (u v : Fin m) :
    above b (Fin.castSucc u) (Fin.castSucc v) = above (unclone x b) u v := by
  unfold above
  rw [decide_eq_decide, sublist_unclone (x := x) hb (Fin.castSucc_ne_last u)
    (Fin.castSucc_ne_last v), merge_castSucc, merge_castSucc]

/-- Margins between outsiders, and between an outsider and x, are those
    without the clones. -/
lemma margZ_cast (hp : ValidP p) (u v : Fin m) :
    margZ p (Fin.castSucc u) (Fin.castSucc v) = margZ (p.map (unclone x)) u v :=
  margZ_congr fun b hb => by
    unfold sgnB
    rw [above_unclone (hp b hb), above_unclone (hp b hb)]

/-- The new clone has the margins of x against every outsider. -/
lemma margZ_last_left (hp : ValidP p) (hcl : ∀ b ∈ p, IsClone x b) {v : Fin m} (hv : v ≠ x) :
    margZ p (Fin.last m) (Fin.castSucc v) = margZ (p.map (unclone x)) x v := by
  rw [← margZ_cast (x := x) hp]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => ?_)
  obtain ⟨h1, h2⟩ := clone_side hv (hp b hb) (hcl b hb)
  unfold above
  rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2]

lemma margZ_last_right (hp : ValidP p) (hcl : ∀ b ∈ p, IsClone x b) {v : Fin m} (hv : v ≠ x) :
    margZ p (Fin.castSucc v) (Fin.last m) = margZ (p.map (unclone x)) v x := by
  rw [margZ_skew hp, margZ_last_left hp hcl hv, margZ_skew (validP_unclone hp), neg_neg]

/-! ### The Lemma for profiles -/

omit [Fintype O] [Fintype X] in
/-- Maximal lotteries do not depend on the names of the candidates. -/
lemma isMaxL_equiv {β γ : Type*} [Fintype β] [Fintype γ] (e : β ≃ γ) (M : γ → γ → ℝ)
    (π : γ → ℝ) : IsMaxL (fun a b => M (e a) (e b)) (π ∘ e) ↔ IsMaxL M π := by
  unfold IsMaxL
  simp only [Function.comp_apply]
  refine and_congr (e.forall_congr fun _ => Iff.rfl) (and_congr (by rw [Fintype.sum_equiv e _ π (fun _ => rfl)])
    ?_)
  have : ∀ b, ∑ a, π (e a) * M (e a) (e b) = ∑ c, π c * M c (e b) := fun b =>
    Fintype.sum_equiv e _ (fun c => π c * M c (e b)) (fun _ => rfl)
  simp only [this]
  exact e.forall_congr fun _ => Iff.rfl

/-- The two clones, x and the new candidate. -/
def cl (x : Fin m) : Fin 2 → Fin (m + 1) := ![Fin.castSucc x, Fin.last m]

/-- The candidates with the clones as outsiders and the two clones. -/
def emb (x : Fin m) : {y : Fin m // y ≠ x} ⊕ Fin 2 → Fin (m + 1)
  | .inl u => Fin.castSucc u.1
  | .inr k => cl x k

lemma emb_bijective (x : Fin m) : Function.Bijective (emb x) := by
  constructor
  · rintro (u | k) (u' | k') h <;> simp only [emb, cl] at h
    · exact congrArg Sum.inl (Subtype.ext (Fin.castSucc_injective _ h))
    · exfalso
      fin_cases k' <;> simp at h
      exact u.2 h
    · exfalso
      fin_cases k <;> simp at h
      · exact u'.2 h.symm
      · exact Fin.castSucc_ne_last _ h.symm
    · fin_cases k <;> fin_cases k' <;> simp at h ⊢
      exact Fin.castSucc_ne_last _ h.symm
  · intro z
    by_cases hz : z = Fin.last m
    · exact ⟨.inr 1, by simp [emb, cl, hz]⟩
    · obtain ⟨y, rfl⟩ : ∃ y : Fin m, Fin.castSucc y = z := ⟨_, merge_ne_last (x := x) hz⟩
      by_cases hy : y = x
      · exact ⟨.inr 0, by simp [emb, cl, hy]⟩
      · exact ⟨.inl ⟨y, hy⟩, rfl⟩

/-- The merge of a lottery on the candidates with the clones. -/
def mergeL (x : Fin m) (π' : Fin (m + 1) → ℝ) (y : Fin m) : ℝ :=
  if y = x then π' (Fin.castSucc x) + π' (Fin.last m) else π' (Fin.castSucc y)

/-- **The Lemma (clones and maximal lotteries), for profiles.** A lottery on
    the candidates of a profile with a pair of clones is maximal exactly when
    its merge is maximal for the profile without the clones and, if the merge
    gives x positive probability, its division among the two clones is maximal
    for their margins, those of the profile restricted to them. -/
theorem lemma_clones_profile (hp : ValidP p) (hcl : ∀ b ∈ p, IsClone x b)
    {π' : Fin (m + 1) → ℝ} (hnn : ∀ z, 0 ≤ π' z) :
    IsMaxLot p π' ↔ IsMaxLot (p.map (unclone x)) (mergeL x π') ∧
      (0 < π' (Fin.castSucc x) + π' (Fin.last m) →
        IsMaxL (fun k l => (margZ p (cl x k) (cl x l) : ℝ))
          (fun k => π' (cl x k) / (π' (Fin.castSucc x) + π' (Fin.last m)))) := by
  classical
  let E := Equiv.ofBijective (emb x) (emb_bijective x)
  let e := Equiv.optionSubtypeNe x
  have he_none : e none = x := rfl
  have he_some : ∀ u, e (some u) = u.1 := fun _ => rfl
  have hE_inl : ∀ u, E (.inl u) = Fin.castSucc u.1 := fun _ => rfl
  have hE_inr : ∀ k, E (.inr k) = cl x k := fun _ => rfl
  have hq := validP_unclone (x := x) hp
  have hc : CloneMargins (fun a b => (margZ (p.map (unclone x)) (e a) (e b) : ℝ))
      (fun a b => (margZ p (E a) (E b) : ℝ)) (fun k l => (margZ p (cl x k) (cl x l) : ℝ)) :=
    { out_out := fun u v => by simp only [hE_inl, he_some, margZ_cast (x := x) hp]
      out_cl := fun u k => by
        simp only [hE_inl, hE_inr, he_some, he_none]
        fin_cases k
        · simp [cl, margZ_cast (x := x) hp]
        · simp [cl, margZ_last_right hp hcl u.2]
      cl_out := fun k u => by
        simp only [hE_inl, hE_inr, he_some, he_none]
        fin_cases k
        · simp [cl, margZ_cast (x := x) hp]
        · simp [cl, margZ_last_left hp hcl u.2]
      cl_cl := fun k l => by simp only [hE_inr] }
  have hG : Skew fun a b => (margZ (p.map (unclone x)) (e a) (e b) : ℝ) := fun a b => by
    simp only [margZ_skew hq (e a) (e b), Int.cast_neg]
  have hH : Skew fun k l => (margZ p (cl x k) (cl x l) : ℝ) := fun k l => by
    simp only [margZ_skew hp (cl x k) (cl x l), Int.cast_neg]
  have hmerge : ClonesMaximal.merge (π' ∘ E) = mergeL x π' ∘ e := by
    funext a
    cases a with
    | none => simp [merge, mergeL, he_none, hE_inr, Fin.sum_univ_two, cl]
    | some u => simp [merge, mergeL, he_some, hE_inl, u.2]
  have hs : ∑ k, (π' ∘ E) (.inr k) = π' (Fin.castSucc x) + π' (Fin.last m) := by
    simp [hE_inr, Fin.sum_univ_two, cl]
  have hdiv : division (π' ∘ E) = fun k => π' (cl x k) / (π' (Fin.castSucc x) + π' (Fin.last m)) := by
    have hs' : ∑ l, π' (cl x l) = π' (Fin.castSucc x) + π' (Fin.last m) := by
      simp [Fin.sum_univ_two, cl]
    funext k
    simp only [division, Function.comp_apply, hE_inr, hs']
  have h1 : IsMaxLot p π' ↔ IsMaxL (fun a b => (margZ p (E a) (E b) : ℝ)) (π' ∘ E) :=
    (isMaxL_equiv E (fun a b => (margZ p a b : ℝ)) π').symm
  have h2 : IsMaxLot (p.map (unclone x)) (mergeL x π') ↔
      IsMaxL (fun a b => (margZ (p.map (unclone x)) (e a) (e b) : ℝ)) (mergeL x π' ∘ e) :=
    (isMaxL_equiv e (fun a b => (margZ (p.map (unclone x)) a b : ℝ)) (mergeL x π')).symm
  rw [h1, lemma_clones hG hH hc (π' := π' ∘ E) (fun a => hnn (E a)), hmerge, ← h2, hs, hdiv]

end Profiles

end ClonesMaximal
