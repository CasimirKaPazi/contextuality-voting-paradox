/-
  The example with six candidates and eight voters of *Equality of Voters and
  Alternatives* (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 6, "What
  the voters leave open" and "The tree of clone sets").

  Setting. The candidate a is replaced by a nonempty set X of clones that every
  ballot ranks equal (`prof X`); for one clone this is the profile of the note. The
  others are b, c, d, e, g, as `inl 0` to `inl 4`. `A π` is the share of the clones
  together. The eight ballots are all different, so drawing the voters is drawing
  the ballots by their shares.

  * `maxSet_eq`: the maximal lotteries give nothing to e and g, and a, b and a, c
    together at most ½ each.
  * `narrow_voter`, `narrow_voters`: each voter fixes one of the two totals, at 0 or
    at ½, and changes nothing if it is fixed already.
  * `pr_half`: both totals are fixed at ½ with probability 1/4; this is the case in
    which the segment from ½b + ½c to ½a + ½d stays open.
  * `pick_A`, `share`: what the last order does to the segment.
  * `uniform_share`, `uniform_example`: with a uniformly random order n clones
    together have (n + 1)/(8(n + 3)), which is 1/16 for a and 3/40 for two clones.
  * `dec_unif`, `tree_share`: the six candidates have only trivial clone sets
    (`no_clones`), and with the order drawn along the tree of clone sets the clones
    together have 1/16 for every X, by `CloneTreeRules.prop11`.
-/

module

public import Mathlib
public import Symmetry.CloneTreeRules

@[expose] public section

open Finset

namespace SixCandidates

open ClonesMaximal MaximalLotteries Narrowing NarrowingRule
open CloneTreeRules (classes cls margW margW_skew treeOf dec_treeOf leaves_treeOf mlRule)
open CloneOrder (Tr Kind leaves ruleT ballotOf)
open ProfileStrengths (IsClones)

variable {X : Type*}

/-- The levels of b, c, d, e, g on the eight ballots. -/
def lv : Fin 8 → Fin 5 → ℤ := ![![0, 2, 2, 1, 3], ![1, 3, 3, 2, 0], ![1, 0, 0, 2, 2], ![2, 1, 1, 0, 0],
  ![2, 0, 2, 3, 1], ![3, 1, 3, 0, 2], ![0, 1, 0, 2, 2], ![1, 2, 1, 0, 0]]

/-- The level of a. -/
def la : Fin 8 → ℤ := ![0, 1, 1, 2, 0, 1, 1, 2]

/-- The profile, with a replaced by clones that every ballot ranks equal. The
    others are b, c, d, e, g. -/
def prof (X : Type*) : Fin 8 → Fin 5 ⊕ X → ℤ := fun i => Sum.elim (lv i) fun _ => la i

/-- The highest level of a ballot. -/
def hi : Fin 8 → ℕ := ![3, 3, 2, 2, 3, 3, 2, 2]

section Sets

variable [Fintype X] [DecidableEq X]

/-- The share of the clones together. -/
def A (π : Fin 5 ⊕ X → ℝ) : ℝ := ∑ k, π (.inr k)

omit [DecidableEq X] in
lemma total (π : Fin 5 ⊕ X → ℝ) (f : Fin 5 ⊕ X → ℝ) (c : ℝ) (hf : ∀ k, f (.inr k) = c) :
    ∑ x, π x * f x = π (.inl 0) * f (.inl 0) + π (.inl 1) * f (.inl 1) + π (.inl 2) * f (.inl 2) +
      π (.inl 3) * f (.inl 3) + π (.inl 4) * f (.inl 4) + A π * c := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_five, A, sum_mul]
  simp only [hf]

omit [DecidableEq X] in
/-- The total of a level. -/
lemma tot_level (i : Fin 8) (v : ℤ) (π : Fin 5 ⊕ X → ℝ) :
    tot (univ.filter fun x => prof X i x = v) π =
      (if lv i 0 = v then π (.inl 0) else 0) + (if lv i 1 = v then π (.inl 1) else 0) +
      (if lv i 2 = v then π (.inl 2) else 0) + (if lv i 3 = v then π (.inl 3) else 0) +
      (if lv i 4 = v then π (.inl 4) else 0) + if la i = v then A π else 0 := by
  rw [tot, sum_filter]
  have h := total π (fun x => if prof X i x = v then 1 else 0) (if la i = v then 1 else 0)
    fun k => rfl
  simp only [mul_ite, mul_one, mul_zero] at h
  exact h

/-- The maximal lotteries with the totals of a, b and of a, c given, if u or v
    are not none. -/
def K (X : Type*) [Fintype X] (u v : Option ℝ) : Set (Fin 5 ⊕ X → ℝ) :=
  {π | (∀ x, 0 ≤ π x) ∧ A π + π (.inl 0) + π (.inl 1) + π (.inl 2) = 1 ∧ π (.inl 3) = 0 ∧
    π (.inl 4) = 0 ∧ A π + π (.inl 0) ≤ 1 / 2 ∧ A π + π (.inl 1) ≤ 1 / 2 ∧
    (∀ r ∈ u, A π + π (.inl 0) = r) ∧ ∀ r ∈ v, A π + π (.inl 1) = r}

/-- The margins, with the candidates in the order b, c, d, e, g, a. -/
def mg : Fin 6 → Fin 6 → ℤ := ![![0, 0, 0, -2, 2, 0], ![0, 0, 0, 2, -2, 0], ![0, 0, 0, 2, 2, 0],
  ![2, -2, -2, 0, 0, 2], ![-2, 2, -2, 0, 0, 2], ![0, 0, 0, -2, -2, 0]]

/-- The place of a candidate in that order. -/
def pl : Fin 5 ⊕ X → Fin 6 := Sum.elim Fin.castSucc fun _ => Fin.last 5

omit [Fintype X] [DecidableEq X] in
lemma marg_eq (x y : Fin 5 ⊕ X) : margW (fun _ => 1) (prof X) x y = (mg (pl x) (pl y) : ℝ) := by
  have h : ∀ p q : Fin 6, ∑ i, Int.sign ((Fin.snoc (lv i) (la i) : Fin 6 → ℤ) p -
      (Fin.snoc (lv i) (la i) : Fin 6 → ℤ) q) = mg p q := by decide +kernel
  have e : ∀ i (x : Fin 5 ⊕ X), prof X i x = (Fin.snoc (lv i) (la i) : Fin 6 → ℤ) (pl x) := by
    rintro i (x | k)
    · simp [prof, pl]
    · exact (Fin.snoc_last (α := fun _ => ℤ) (la i) (lv i)).symm
  rw [← h]
  simp only [margW, one_mul, ProfileStrengths.cmp, e]
  push_cast; rfl

omit [DecidableEq X] in
/-- **The maximal lotteries.** -/
theorem maxSet_eq [Nonempty X] : maxSet (margW (fun _ => 1) (prof X)) = K X none none := by
  have k₀ : X := Classical.arbitrary X
  ext π
  have hA : 0 ≤ A π ↔ 0 ≤ A π := Iff.rfl
  have key : ∀ y, ∑ x, π x * margW (fun _ => 1) (prof X) x y = π (.inl 0) * mg 0 (pl y) +
      π (.inl 1) * mg 1 (pl y) + π (.inl 2) * mg 2 (pl y) + π (.inl 3) * mg 3 (pl y) +
      π (.inl 4) * mg 4 (pl y) + A π * mg 5 (pl y) := fun y => by
    simp only [marg_eq]
    exact total π (fun x => (mg (pl x) (pl y) : ℝ)) (mg 5 (pl y)) fun k => rfl
  have hs : ∑ x, π x = π (.inl 0) + π (.inl 1) + π (.inl 2) + π (.inl 3) + π (.inl 4) + A π := by
    have := total π (fun _ => 1) 1 fun _ => rfl
    simpa using this
  simp only [maxSet, Set.mem_ofPred_eq, IsMaxL, key, hs, K, Option.not_mem_none, false_implies,
    implies_true, and_true]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have c0 := h2 (.inl 0); have c1 := h2 (.inl 1); have c2 := h2 (.inl 2)
    have c3 := h2 (.inl 3); have c4 := h2 (.inl 4)
    simp [pl, mg] at c0 c1 c2 c3 c4
    have p3 := h0 (.inl 3); have p4 := h0 (.inl 4)
    exact ⟨h0, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h3, h4, h5, h6⟩
    refine ⟨h0, by linarith, ?_⟩
    rintro (y | k)
    · fin_cases y <;> simp [pl, mg, h3, h4] <;> linarith
    · simp [pl, mg, h3, h4]

end Sets

/-! ### Narrowing by a voter -/

section Voter

variable [Fintype X]

lemma mem_K {u v : Option ℝ} {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2)
    (hu : ∀ r ∈ u, a = r) (hv : ∀ r ∈ v, b = r) :
    ∃ π ∈ K X u v, A π + π (.inl 0) = a ∧ A π + π (.inl 1) = b := by
  let π : Fin 5 ⊕ X → ℝ := Sum.elim ![a, b, 1 - a - b, 0, 0] fun _ => 0
  have hA : A π = 0 := by simp [A, π]
  refine ⟨π, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩, ?_, ?_⟩
  · rintro (x | k)
    · fin_cases x <;> simp [π] <;> linarith
    · simp [π]
  all_goals try simp only [hA, zero_add]
  · simp [π]
  · simp [π]
  · simp [π]
  · simpa [π] using ha'
  · simpa [π] using hb'
  · simpa [π] using hu r hr
  · simpa [π] using hv r hr
  · simp [π]
  · simp [π]

omit [Fintype X] in
lemma narrow_const {β : Type*} : ∀ (L : List (Finset β)) (S : Set (β → ℝ)),
    (∀ C ∈ L, ∀ p ∈ S, ∀ q ∈ S, tot C p = tot C q) → narrowL L S = S
  | [], _, _ => rfl
  | C :: L, S, h => by
    have h1 : N (tot C) S = S := by
      ext p
      exact ⟨fun hp => hp.1, fun hp => ⟨hp, fun q hq => (h C (by simp) q hq p hp).le⟩⟩
    show narrowL L (N (tot C) S) = S
    rw [h1]
    exact narrow_const L S fun C hC => h C (by simp [hC])

/-- What voter i fixes: the total of a and b, or of a and c. -/
noncomputable def eff (i : Fin 8) (uv : Option ℝ × Option ℝ) : Option ℝ × Option ℝ :=
  if i.val < 4 then (uv.1.orElse fun _ => some (if i.val < 2 then 0 else 1 / 2), uv.2)
  else (uv.1, uv.2.orElse fun _ => some (if i.val < 6 then 0 else 1 / 2))

/-- The admissible values. -/
def Adm (u : Option ℝ) : Prop := ∀ r ∈ u, r = 0 ∨ r = 1 / 2

lemma classes_prof [DecidableEq X] [Nonempty X] (i : Fin 8) : classes (prof X i) =
    ((List.range (hi i + 1)).reverse.map fun n : ℕ => univ.filter fun x => prof X i x = (n : ℤ)) := by
  have k₀ : X := Classical.arbitrary X
  have h1 : ((univ : Finset (Fin 5 ⊕ X)).image (prof X i)).sort (· ≥ ·) =
      (List.range (hi i + 1)).reverse.map (fun n : ℕ => (n : ℤ)) := by
    refine CloneTreeRules.sort_eq ?_ fun v => ?_
    · rw [List.pairwise_map, List.pairwise_reverse]
      exact (List.pairwise_lt_range).imp fun h => by exact_mod_cast h
    · have h2 : ∀ i : Fin 8, ∀ n ∈ List.range (hi i + 1), (∃ x, lv i x = (n : ℤ)) ∨ la i = n := by
        decide +kernel
      have h3 : ∀ i : Fin 8, (∀ x, ∃ n ∈ List.range (hi i + 1), (n : ℤ) = lv i x) ∧
          ∃ n ∈ List.range (hi i + 1), (n : ℤ) = la i := by decide +kernel
      simp only [List.mem_map, List.mem_reverse, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨n, hn, rfl⟩
        rcases h2 i n hn with ⟨x, hx⟩ | h
        · exact ⟨.inl x, hx⟩
        · exact ⟨.inr k₀, h⟩
      · rintro ⟨x | k, rfl⟩
        · exact (h3 i).1 x
        · exact (h3 i).2
  unfold classes cls
  rw [h1, List.map_map]
  rfl

/-- The levels above the class that the voter narrows by, that class, and the
    levels below. -/
def above : Fin 8 → List ℕ := ![[3], [], [2], [], [3], [], [2], []]
def own : Fin 8 → ℕ := ![2, 3, 1, 2, 2, 3, 1, 2]
def below : Fin 8 → List ℕ := ![[1, 0], [2, 1, 0], [0], [1, 0], [1, 0], [2, 1, 0], [0], [1, 0]]

lemma levels : ∀ i, (List.range (hi i + 1)).reverse = above i ++ own i :: below i := by
  decide +kernel

omit [Fintype X] in
/-- Narrowing by a ballot whose class totals are functions of one quantity s on S,
    where the first class that depends on s is largest at s = r. -/
lemma narrow_gen {β : Type*} {L₁ L₂ : List (Finset β)} {C : Finset β} {S : Set (β → ℝ)}
    {s : (β → ℝ) → ℝ} {r : ℝ} (hne : ∃ q ∈ S, s q = r)
    (h1 : ∀ D ∈ L₁, ∀ p ∈ S, ∀ q ∈ S, tot D p = tot D q)
    (h2 : ∀ D ∈ L₂, ∀ p ∈ S, ∀ q ∈ S, s p = s q → tot D p = tot D q)
    (h3 : ∀ p ∈ S, ∀ q ∈ S, s q = r → tot C p ≤ tot C q ∧ (tot C p = tot C q → s p = r)) :
    narrowL (L₁ ++ C :: L₂) S = {p ∈ S | s p = r} := by
  rw [narrowL_append, narrow_const L₁ S h1]
  show narrowL L₂ (N (tot C) S) = _
  have e : N (tot C) S = {p ∈ S | s p = r} := by
    obtain ⟨q, hq, hqr⟩ := hne
    ext p
    constructor
    · rintro ⟨hp, hmax⟩
      obtain ⟨h4, h5⟩ := h3 p hp q hq hqr
      exact ⟨hp, h5 (le_antisymm h4 (hmax q hq))⟩
    · rintro ⟨hp, hpr⟩
      exact ⟨hp, fun q' hq' => (h3 q' hq' p hp hpr).1⟩
  rw [e]
  exact narrow_const L₂ _ fun D hD p hp q hq => h2 D hD p hp.1 q hq.1 (hp.2.trans hq.2.symm)

/-- The quantity a voter decides: the total of a and b, or that of a and c. -/
def qty (i : Fin 8) (π : Fin 5 ⊕ X → ℝ) : ℝ :=
  if i.val < 4 then A π + π (.inl 0) else A π + π (.inl 1)

/-- The value the voter wants. -/
noncomputable def want (i : Fin 8) : ℝ := if i.val % 4 < 2 then 0 else 1 / 2

/-- **One voter.** -/
theorem narrow_voter [DecidableEq X] [Nonempty X] (i : Fin 8) {u v : Option ℝ} (hu : Adm u)
    (hv : Adm v) : narrowL (classes (prof X i)) (K X u v) = K X (eff i (u, v)).1 (eff i (u, v)).2 := by
  have hl : ∀ n : ℕ, ∀ p ∈ K X u v, ∀ q ∈ K X u v, qty i p = qty i q →
      tot (univ.filter fun x => prof X i x = (n : ℤ)) p =
        tot (univ.filter fun x => prof X i x = (n : ℤ)) q := by
    rintro n p ⟨-, p1, p3, p4, -⟩ q ⟨-, q1, q3, q4, -⟩ h
    rw [tot_level, tot_level, p3, p4, q3, q4]
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨
        (¬ (0 : ℤ) = n ∧ ¬ (1 : ℤ) = n ∧ ¬ (2 : ℤ) = n ∧ ¬ (3 : ℤ) = n) := by omega
    rcases hn with rfl | rfl | rfl | rfl | ⟨n0, n1, n2, n3⟩
    · fin_cases i <;> simp [qty, lv, la] at h ⊢ <;> linarith
    · fin_cases i <;> simp [qty, lv, la] at h ⊢ <;> linarith
    · fin_cases i <;> simp [qty, lv, la] at h ⊢ <;> linarith
    · fin_cases i <;> simp [qty, lv, la] at h ⊢ <;> linarith
    · fin_cases i <;> simp [lv, la, n0, n1, n2, n3]
  rw [classes_prof, levels, List.map_append, List.map_cons]
  -- the quantity is already fixed
  by_cases hfix : ∀ p ∈ K X u v, ∀ q ∈ K X u v, qty i p = qty i q
  · rw [narrow_const _ _ fun C hC p hp q hq => ?_]
    · -- then the voter changes nothing
      have hsome : ∀ w : Option ℝ, (∃ r, w = some r) → ∀ r', w.orElse (fun _ => some r') = w := by
        rintro _ ⟨r, rfl⟩ r'; rfl
      have hz : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have bnd : ∀ w : Option ℝ, Adm w → ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 / 2 ∧ ∀ r ∈ w, b = r := by
        rintro (_ | r) hw
        · exact ⟨0, le_rfl, hz, by simp⟩
        · refine ⟨r, ?_, ?_, by simp⟩ <;> rcases hw r rfl with h | h <;> rw [h] <;> norm_num
      by_cases hi4 : i.val < 4
      · have : ∃ r, u = some r := by
          by_contra hno
          have hun : u = none := Option.eq_none_iff_forall_ne_some.2 fun r h => hno ⟨r, h⟩
          obtain ⟨b, hb0, hb1, hb⟩ := bnd v hv
          subst hun
          obtain ⟨p, hp, hp1, -⟩ := mem_K (X := X) (u := none) (v := v) le_rfl hz hb0 hb1 (by simp) hb
          obtain ⟨q, hq, hq1, -⟩ := mem_K (X := X) (u := none) (v := v) hz le_rfl hb0 hb1 (by simp) hb
          have := hfix p hp q hq
          simp only [qty, hi4, ite_true, hp1, hq1] at this
          norm_num at this
        simp only [eff, hi4, ite_true, hsome u this]
      · have : ∃ r, v = some r := by
          by_contra hno
          have hvn : v = none := Option.eq_none_iff_forall_ne_some.2 fun r h => hno ⟨r, h⟩
          obtain ⟨b, hb0, hb1, hb⟩ := bnd u hu
          subst hvn
          obtain ⟨p, hp, -, hp1⟩ := mem_K (X := X) (u := u) (v := none) hb0 hb1 le_rfl hz hb (by simp)
          obtain ⟨q, hq, -, hq1⟩ := mem_K (X := X) (u := u) (v := none) hb0 hb1 hz le_rfl hb (by simp)
          have := hfix p hp q hq
          simp only [qty, hi4, ite_false, hp1, hq1] at this
          norm_num at this
        simp only [eff, hi4, ite_false, hsome v this]
    · have : ∃ n : ℕ, C = univ.filter fun x => prof X i x = (n : ℤ) := by
        rcases List.mem_append.1 hC with h | h
        · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h; exact ⟨n, rfl⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact ⟨_, rfl⟩
          · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h; exact ⟨n, rfl⟩
      obtain ⟨n, rfl⟩ := this
      exact hl n p hp q hq (hfix p hp q hq)
  -- otherwise it is open
  have hopen : if i.val < 4 then u = none else v = none := by
    by_contra hno
    apply hfix
    rintro p ⟨-, -, -, -, -, -, p1, p2⟩ q ⟨-, -, -, -, -, -, q1, q2⟩
    by_cases hi4 : i.val < 4
    · simp only [hi4, ite_true] at hno
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hno
      simp only [qty, hi4, ite_true, p1 r hr, q1 r hr]
    · simp only [hi4, ite_false] at hno
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hno
      simp only [qty, hi4, ite_false, p2 r hr, q2 r hr]
  have bnd : ∀ w : Option ℝ, Adm w → ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 / 2 ∧ ∀ r ∈ w, b = r := by
    rintro (_ | r) hw
    · exact ⟨0, le_rfl, by norm_num, by simp⟩
    · refine ⟨r, ?_, ?_, by simp⟩ <;> rcases hw r rfl with h | h <;> rw [h] <;> norm_num
  have hw0 : 0 ≤ want i ∧ want i ≤ 1 / 2 := by unfold want; split_ifs <;> norm_num
  rw [narrow_gen (s := qty i) (r := want i) ?_ ?_ ?_ ?_]
  · ext p
    by_cases hi4 : i.val < 4
    · simp only [hi4, ite_true] at hopen
      subst hopen
      have hwi : want i = if i.val < 2 then 0 else 1 / 2 := by
        unfold want; congr 1; exact propext (by omega)
      simp only [K, Set.mem_ofPred_eq, qty, eff, hi4, ite_true, Option.orElse_none, hwi,
        Option.mem_some_iff, forall_eq', Option.not_mem_none, false_implies, implies_true, true_and]
      tauto
    · simp only [hi4, ite_false] at hopen
      subst hopen
      have hwi : want i = if i.val < 6 then 0 else 1 / 2 := by
        unfold want; congr 1; exact propext (by omega)
      simp only [K, Set.mem_ofPred_eq, qty, eff, hi4, ite_false, Option.orElse_none, hwi,
        Option.mem_some_iff, forall_eq', Option.not_mem_none, false_implies, implies_true, and_true]
      tauto
  · by_cases hi4 : i.val < 4
    · simp only [hi4, ite_true] at hopen
      subst hopen
      obtain ⟨b, hb0, hb1, hb⟩ := bnd v hv
      obtain ⟨p, hp, hp1, -⟩ := mem_K (X := X) (u := none) (v := v) hw0.1 hw0.2 hb0 hb1 (by simp) hb
      exact ⟨p, hp, by simp only [qty, hi4, ite_true, hp1]⟩
    · simp only [hi4, ite_false] at hopen
      subst hopen
      obtain ⟨b, hb0, hb1, hb⟩ := bnd u hu
      obtain ⟨p, hp, -, hp1⟩ := mem_K (X := X) (u := u) (v := none) hb0 hb1 hw0.1 hw0.2 hb (by simp)
      exact ⟨p, hp, by simp only [qty, hi4, ite_false, hp1]⟩
  · rintro D hD p ⟨-, p1, p3, p4, -⟩ q ⟨-, q1, q3, q4, -⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hD
    rw [tot_level, tot_level, p3, p4, q3, q4]
    fin_cases i <;> simp [above] at hn <;> subst hn <;> simp [lv, la]
  · rintro D hD p hp q hq h
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hD
    exact hl n p hp q hq h
  · rintro p ⟨p0, p1, p3, p4, p5, p6, -⟩ q ⟨q0, q1, q3, q4, q5, q6, -⟩ h
    have hA : 0 ≤ A p := sum_nonneg fun k _ => p0 _
    have p00 := p0 (.inl 0); have p01 := p0 (.inl 1)
    rw [tot_level, tot_level, p3, p4, q3, q4]
    fin_cases i <;> simp [own, lv, la, qty, want] at h ⊢ <;>
      exact ⟨by linarith, fun h' => by linarith⟩

/-- What the voters fix, drawn in the order s. -/
noncomputable def UV (s : List (Fin 8)) (uv : Option ℝ × Option ℝ) : Option ℝ × Option ℝ :=
  s.foldl (fun uv i => eff i uv) uv

lemma adm_eff (i : Fin 8) {uv : Option ℝ × Option ℝ} (h : Adm uv.1 ∧ Adm uv.2) :
    Adm (eff i uv).1 ∧ Adm (eff i uv).2 := by
  obtain ⟨u, v⟩ := uv
  have key : ∀ (w : Option ℝ) (P : Prop) [Decidable P], Adm w →
      Adm (w.orElse fun _ => some (if P then 0 else 1 / 2)) := by
    rintro (_ | r) P _ hw
    · rintro r hr
      simp only [Option.orElse_none, Option.mem_some_iff] at hr
      rw [← hr]; split_ifs <;> simp
    · exact hw
  by_cases hi4 : i.val < 4
  · simp only [eff, hi4, ite_true]
    exact ⟨key u (i.val < 2) h.1, h.2⟩
  · simp only [eff, hi4, ite_false]
    exact ⟨h.1, key v (i.val < 6) h.2⟩

/-- **All voters.** -/
theorem narrow_voters [DecidableEq X] [Nonempty X] : ∀ (s : List (Fin 8)) (uv : Option ℝ × Option ℝ),
    Adm uv.1 ∧ Adm uv.2 → narrowSeq (s.map fun i => classes (prof X i)) (K X uv.1 uv.2) =
      K X (UV s uv).1 (UV s uv).2
  | [], _, _ => rfl
  | i :: s, uv, h => by
    show narrowSeq (s.map fun i => classes (prof X i)) (narrowL (classes (prof X i)) (K X uv.1 uv.2)) = _
    rw [narrow_voter i h.1 h.2]
    exact narrow_voters s (eff i uv) (adm_eff i h)

end Voter

/-! ### The last order -/

section Order

variable [Fintype X] [DecidableEq X]

/-- The candidates other than e and g. -/
def inT (x : Fin 5 ⊕ X) : Bool := match x with
  | .inl u => u.val < 3
  | .inr _ => true

/-- The clones and d, which want the end ½a + ½d of the segment. -/
def good (x : Fin 5 ⊕ X) : Bool := match x with
  | .inl u => u.val = 2
  | .inr _ => true

/-- The first candidate of the order other than e and g is a clone or d. -/
def goodFirst (o : List (Fin 5 ⊕ X)) : Prop := ∃ x ∈ o.find? inT, good x = true

/-- **The lottery left by the order**, the share of the clones together. -/
theorem pick_A [Nonempty X] {u v : ℝ} (hu : u = 0 ∨ u = 1 / 2) (hv : v = 0 ∨ v = 1 / 2)
    (hK : IsCompact (K X (some u) (some v))) {o : List (Fin 5 ⊕ X)} (ho : ∀ x, x ∈ o) [Decidable (goodFirst o)] :
    A (pick (narrowL (ballotOf o) (K X (some u) (some v)))) =
      if u = 1 / 2 ∧ v = 1 / 2 ∧ goodFirst o then 1 / 2 else 0 := by
  have hu' : 0 ≤ u ∧ u ≤ 1 / 2 := by rcases hu with h | h <;> rw [h] <;> norm_num
  have hv' : 0 ≤ v ∧ v ≤ 1 / 2 := by rcases hv with h | h <;> rw [h] <;> norm_num
  obtain ⟨q, hq, -⟩ := mem_K (X := X) (u := some u) (v := some v) hu'.1 hu'.2 hv'.1 hv'.2
    (by simp) (by simp)
  have hne := (narrowL_compact (ballotOf o) hK ⟨q, hq⟩).2
  have hp := pick_mem hne
  set p := pick (narrowL (ballotOf o) (K X (some u) (some v)))
  have hpK := narrowL_subset _ _ hp
  have hA0 : ∀ π ∈ K X (some u) (some v), 0 ≤ A π := fun π h => sum_nonneg fun k _ => h.1 _
  have hpu := hpK.2.2.2.2.2.2.1 u rfl
  have hpv := hpK.2.2.2.2.2.2.2 v rfl
  by_cases huv : u = 1 / 2 ∧ v = 1 / 2
  swap
  · rw [ite_eq_right fun h => huv ⟨h.1, h.2.1⟩]
    have h0 := hpK.1 (.inl 0)
    have h1 := hpK.1 (.inl 1)
    have h2 := hA0 p hpK
    rcases hu with h | h
    · linarith
    · rcases hv with h' | h'
      · linarith
      · exact absurd ⟨h, h'⟩ huv
  obtain ⟨rfl, rfl⟩ := huv
  -- the first candidate other than e and g
  have k₀ : X := Classical.arbitrary X
  obtain ⟨x, hx⟩ : ∃ x, o.find? inT = some x :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨.inr k₀, ho _, rfl⟩)
  obtain ⟨hxT, o₁, o₂, rfl, ho₁⟩ := List.find?_eq_some_iff_append.1 hx
  have hmax : ∀ q ∈ K X (some (1 / 2)) (some (1 / 2)), q x ≤ p x := by
    have e1 : ballotOf (o₁ ++ x :: o₂) = ballotOf o₁ ++ {x} :: ballotOf o₂ := by simp [ballotOf]
    rw [e1, narrowL_append, narrow_const (ballotOf o₁)] at hp
    · have h1 : p ∈ N (tot {x}) (K X (some (1 / 2)) (some (1 / 2))) := narrowL_subset (ballotOf o₂) _ hp
      intro q hq
      have := h1.2 q hq
      simpa [tot] using this
    · intro C hC a ha b hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hC
      have hyT := ho₁ y hy
      have hz : ∀ π ∈ K X (some (1 / 2)) (some (1 / 2)), π y = 0 := fun π hπ => by
        rcases y with y | k
        · have : y = 3 ∨ y = 4 := by simp [inT] at hyT; omega
          rcases this with rfl | rfl
          · exact hπ.2.2.1
          · exact hπ.2.2.2.1
        · simp [inT] at hyT
      simp [tot, hz a ha, hz b hb]
  have hgf : goodFirst (o₁ ++ x :: o₂) ↔ good x = true := by
    simp only [goodFirst, hx, Option.mem_some_iff, exists_eq_left']
  have hsum := hpK.2.1
  have hp0 := hpK.1 (.inl 0)
  -- the two ends of the segment
  have lowK : (Sum.elim ![1 / 2, 1 / 2, 0, 0, 0] fun _ => 0 : Fin 5 ⊕ X → ℝ) ∈
      K X (some (1 / 2)) (some (1 / 2)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | k)
      · fin_cases x <;> simp
      · simp
    all_goals simp [A]
    norm_num
  have highK : ∀ k : X, (Sum.elim ![0, 0, 1 / 2, 0, 0] (Pi.single k (1 / 2)) : Fin 5 ⊕ X → ℝ) ∈
      K X (some (1 / 2)) (some (1 / 2)) := fun k => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | l)
      · fin_cases x <;> simp
      · by_cases h : l = k
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
    all_goals simp [A]
    norm_num
  by_cases hg : good x = true
  · rw [ite_eq_left ⟨rfl, rfl, hgf.2 hg⟩]
    rcases x with x | k
    · have : x = 2 := by simp [good] at hg; omega
      subst this
      have := hmax _ (highK k₀)
      simp at this
      linarith
    · have h1 := hmax _ (highK k)
      simp at h1
      have h2 : p (.inr k) ≤ A p := single_le_sum (f := fun k => p (.inr k)) (fun l _ => hpK.1 _) (mem_univ k)
      linarith
  · rw [ite_eq_right fun h => hg (hgf.1 h.2.2)]
    have h2 := hA0 p hpK
    have hx01 : x = .inl 0 ∨ x = .inl 1 := by
      rcases x with x | k
      · simp [inT] at hxT
        simp [good] at hg
        have : x = 0 ∨ x = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [good] at hg
    rcases hx01 with rfl | rfl
    · have := hmax _ lowK
      simp at this
      linarith
    · have := hmax _ lowK
      simp at this
      linarith

end Order

/-! ### A uniformly random order -/

section Uniform

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The tree with all candidates below the root: a uniformly random order. -/
noncomputable def unif (α : Type*) [Fintype α] : Tr α := .node .perm ((univ : Finset α).toList.map .leaf)

omit [Fintype α] [DecidableEq α] in
lemma E_singles {M : Type*} [AddCommGroup M] [Module ℝ M] : ∀ (l : List α) (g : List α → M),
    CloneOrder.E (CloneOrder.seqD (l.map fun a => CloneOrder.dist (.leaf a))) g = g l
  | [], g => CloneOrder.E_seqD_nil g
  | a :: l, g => by
    rw [List.map_cons, CloneOrder.E_seqD_cons]
    simp only [E_singles l]
    simp [CloneOrder.dist, CloneOrder.E]

omit [DecidableEq α] in
lemma E_unif (g : List α → ℝ) : CloneOrder.E (CloneOrder.dist (unif α)) g =
    ((univ : Finset α).toList.permutations.map fun o =>
      (((univ : Finset α).toList.length.factorial : ℝ)⁻¹) * g o).sum := by
  rw [unif, CloneOrder.dist_perm, List.map_map, CloneOrder.permD_map, CloneOrder.E_flatMap]
  congr 1
  refine List.map_congr_left fun o _ => ?_
  rw [CloneOrder.E_scale, smul_eq_mul]
  congr 1
  exact E_singles o g

omit [DecidableEq α] in
/-- Renaming the candidates does not change a uniformly random order. -/
lemma E_unif_map (τ : Equiv.Perm α) (g : List α → ℝ) :
    CloneOrder.E (CloneOrder.dist (unif α)) (fun o => g (o.map τ)) =
      CloneOrder.E (CloneOrder.dist (unif α)) g := by
  rw [E_unif, E_unif]
  have h1 : ((univ : Finset α).toList.map τ).Perm (univ : Finset α).toList :=
    (List.perm_ext_iff_of_nodup ((nodup_toList _).map τ.injective) (nodup_toList _)).2 fun a => by
      simp only [List.mem_map, mem_toList, mem_univ, true_and, iff_true]
      exact τ.surjective a
  have h2 := h1.permutations
  rw [← List.map_permutations] at h2
  have h3 := (h2.map fun o => (((univ : Finset α).toList.length.factorial : ℝ)⁻¹) * g o).sum_eq
  rw [List.map_map] at h3
  exact h3

omit [DecidableEq α] in
lemma E_unif_congr {g h : List α → ℝ} (H : ∀ o, (∀ a, a ∈ o) → g o = h o) :
    CloneOrder.E (CloneOrder.dist (unif α)) g = CloneOrder.E (CloneOrder.dist (unif α)) h := by
  refine CloneOrder.E_congr fun p hp => H _ fun a => ?_
  refine (CloneOrder.supp_dist _ p hp).mem_iff.2 ?_
  rw [unif, CloneOrder.leaves_node, List.flatMap_map]
  simp [CloneOrder.leaves]

omit [Fintype α] [DecidableEq α] in
lemma sum_list_comm {β : Type*} (Y : Finset β) (F : β → List α → ℝ) : ∀ l : List (List α),
    ∑ y ∈ Y, (l.map (F y)).sum = (l.map fun o => ∑ y ∈ Y, F y o).sum
  | [] => by simp
  | o :: l => by simp [sum_add_distrib, sum_list_comm Y F l]

/-- **The first of T in a uniformly random order** is equally likely to be any
    member of T. -/
lemma first_prob (T : α → Bool) {x : α} (hx : T x = true) :
    ((univ.filter fun a => T a = true).card : ℝ) *
      CloneOrder.E (CloneOrder.dist (unif α)) (fun o => if o.find? T = some x then 1 else 0) = 1 := by
  set f : α → ℝ := fun x =>
    CloneOrder.E (CloneOrder.dist (unif α)) fun o => if o.find? T = some x then 1 else 0
  have hswap : ∀ y, T y = true → f y = f x := by
    intro y hy
    show _ = CloneOrder.E (CloneOrder.dist (unif α)) fun o => if o.find? T = some x then 1 else 0
    rw [← E_unif_map (Equiv.swap x y)]
    refine congrArg (CloneOrder.E (CloneOrder.dist (unif α))) (funext fun o => ?_)
    have hT : T ∘ Equiv.swap x y = T := by
      funext a
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hx, hy]
      · rw [h2, hx, hy]
      · rfl
    have h1 : (o.map (Equiv.swap x y)).find? T = (o.find? T).map (Equiv.swap x y) := by
      rw [List.find?_map, hT]
    rw [h1]
    congr 1
    refine propext ⟨fun h => by rw [h]; simp, fun h => ?_⟩
    obtain ⟨a, ha, hax⟩ := Option.map_eq_some_iff.1 h
    rw [ha]
    congr 1
    have := congrArg (Equiv.swap x y) hax
    simpa using this
  have hsum : ∑ y ∈ univ.filter (fun a => T a = true), f y = 1 := by
    have e1 : ∑ y ∈ univ.filter (fun a => T a = true), f y =
        CloneOrder.E (CloneOrder.dist (unif α)) fun o =>
          ∑ y ∈ univ.filter (fun a => T a = true), if o.find? T = some y then (1 : ℝ) else 0 := by
      simp only [f, E_unif]
      rw [sum_list_comm]
      congr 1
      exact List.map_congr_left fun o _ => by rw [mul_sum]
    rw [e1, E_unif_congr (h := fun _ => 1) fun o ho => ?_, CloneOrder.E_const, CloneOrder.mass_dist,
      one_smul]
    obtain ⟨a, ha⟩ : ∃ a, o.find? T = some a :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, ho x, hx⟩)
    have haT := List.find?_some ha
    rw [sum_eq_single a (fun b _ hb => ite_eq_right fun h => hb (by rw [ha] at h; exact (Option.some.inj h).symm))
      fun h => absurd (mem_filter.2 ⟨mem_univ a, haT⟩) h, ite_eq_left ha]
  rw [sum_congr rfl fun y hy => hswap y (mem_filter.1 hy).2, sum_const, nsmul_eq_mul] at hsum
  exact hsum

end Uniform

/-! ### The voters -/

section Draw

/-- With equal weights, renaming the voters does not change the order in which
    they come up. -/
lemma E_perm {M : Type*} [AddCommGroup M] [Module ℝ M] (σ : Equiv.Perm (Fin 8)) :
    ∀ (D : Finset (Fin 8)) (g : List (Fin 8) → M),
      DrawnVoters.E (fun _ => (1 : ℝ)) D (fun s => g (s.map σ)) =
        DrawnVoters.E (fun _ => (1 : ℝ)) (D.image σ) g := by
  intro D
  induction h : D.card generalizing D with
  | zero => intro g; rw [card_eq_zero] at h; subst h; simp [DrawnVoters.E_empty]
  | succ n ih =>
    intro g
    have hD : D ≠ ∅ := fun h' => by simp [h'] at h
    have hD' : D.image σ ≠ ∅ := fun h' => hD (image_eq_empty.1 h')
    rw [DrawnVoters.E_ne _ hD, DrawnVoters.E_ne _ hD', sum_image fun a _ b _ h => σ.injective h]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_const, sum_const, card_image_of_injective _ σ.injective]
    congr 1
    have := ih (D.erase i) (by rw [card_erase_of_mem hi, h]; rfl) fun s => g (σ i :: s)
    rw [image_erase σ.injective] at this
    exact this

/-- Only sequences that contain all voters matter. -/
lemma E_congr_all {M : Type*} [AddCommGroup M] [Module ℝ M] {w : Fin 8 → ℝ} :
    ∀ (D : Finset (Fin 8)) (g h : List (Fin 8) → M), (∀ s, (∀ i ∈ D, i ∈ s) → g s = h s) →
      DrawnVoters.E w D g = DrawnVoters.E w D h := by
  intro D
  induction hc : D.card generalizing D with
  | zero =>
    intro g h H
    rw [card_eq_zero] at hc; subst hc
    rw [DrawnVoters.E_empty, DrawnVoters.E_empty]; exact H [] (by simp)
  | succ n ih =>
    intro g h H
    have hD : D ≠ ∅ := fun h' => by simp [h'] at hc
    rw [DrawnVoters.E_ne _ hD, DrawnVoters.E_ne _ hD]
    refine sum_congr rfl fun i hi => ?_
    rw [ih (D.erase i) (by rw [card_erase_of_mem hi, hc]; rfl) _ (fun s => h (i :: s)) fun s hs => ?_]
    refine H _ fun j hj => ?_
    by_cases hji : j = i
    · rw [hji]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs j (mem_erase.2 ⟨hji, hj⟩))

/-- The start, with nothing fixed. -/
def nn : Option ℝ × Option ℝ := (none, none)

lemma UV_adm (s : List (Fin 8)) : ∀ uv : Option ℝ × Option ℝ, Adm uv.1 ∧ Adm uv.2 →
    Adm (UV s uv).1 ∧ Adm (UV s uv).2 := by
  induction s with
  | nil => exact fun _ h => h
  | cons i s ih => exact fun uv h => ih _ (adm_eff i h)

lemma UV_keep (s : List (Fin 8)) : ∀ uv : Option ℝ × Option ℝ,
    (uv.1.isSome → (UV s uv).1.isSome) ∧ (uv.2.isSome → (UV s uv).2.isSome) := by
  induction s with
  | nil => exact fun _ => ⟨id, id⟩
  | cons i s ih =>
    rintro ⟨u, v⟩
    refine ⟨fun h => (ih _).1 ?_, fun h => (ih _).2 ?_⟩ <;>
      (by_cases hi4 : i.val < 4 <;> simp only [eff, hi4, ite_true, ite_false] <;>
        first | exact h | (cases u <;> simp))

lemma UV_some {s : List (Fin 8)} (hs : ∀ i, i ∈ s) :
    (UV s nn).1.isSome ∧ (UV s nn).2.isSome := by
  have key : ∀ (i : Fin 8) (s : List (Fin 8)) (uv : Option ℝ × Option ℝ), i ∈ s →
      (i.val < 4 → (UV s uv).1.isSome) ∧ (¬ i.val < 4 → (UV s uv).2.isSome) := by
    intro i s
    induction s with
    | nil => intro _ h; simp at h
    | cons j s ih =>
      rintro ⟨u, v⟩ h
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨fun hi => (UV_keep s _).1 ?_, fun hi => (UV_keep s _).2 ?_⟩
        · simp only [eff, hi, ite_true]; cases u <;> simp
        · simp only [eff, hi, ite_false]; cases v <;> simp
      · exact ih _ h
  exact ⟨(key 0 s nn (hs 0)).1 (by decide), (key 4 s nn (hs 4)).2 (by decide)⟩

/-- Exchanging 0 and ½ for one of the two quantities. -/
noncomputable def flip (u : Option ℝ) : Option ℝ := u.map fun r => 1 / 2 - r

/-- Exchanging the voters who want 0 with those who want ½. -/
def σ₁ : Equiv.Perm (Fin 8) := Equiv.swap 0 2 * Equiv.swap 1 3
def σ₂ : Equiv.Perm (Fin 8) := Equiv.swap 4 6 * Equiv.swap 5 7

lemma UV_flip₁ (s : List (Fin 8)) : ∀ u v : Option ℝ,
    UV (s.map σ₁) (flip u, v) = (flip (UV s (u, v)).1, (UV s (u, v)).2) := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons i s ih =>
    intro u v
    have h : eff (σ₁ i) (flip u, v) = (flip (eff i (u, v)).1, (eff i (u, v)).2) := by
      have h1 : ∀ i : Fin 8, ((σ₁ i).val < 4 ↔ i.val < 4) ∧ ((σ₁ i).val < 6 ↔ i.val < 6) ∧
          (i.val < 4 → ((σ₁ i).val < 2 ↔ ¬ i.val < 2)) := by decide +kernel
      obtain ⟨a1, a2, a3⟩ := h1 i
      by_cases hi4 : i.val < 4
      · simp only [eff, a1, hi4, ite_true, a3 hi4]
        cases u <;> by_cases hi2 : i.val < 2 <;> simp [flip, hi2]
      · simp only [eff, a1, a2, hi4, ite_false]
    show UV (s.map σ₁) (eff (σ₁ i) (flip u, v)) = _
    rw [h, ih]
    rfl

lemma UV_flip₂ (s : List (Fin 8)) : ∀ u v : Option ℝ,
    UV (s.map σ₂) (u, flip v) = ((UV s (u, v)).1, flip (UV s (u, v)).2) := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons i s ih =>
    intro u v
    have h : eff (σ₂ i) (u, flip v) = ((eff i (u, v)).1, flip (eff i (u, v)).2) := by
      have h1 : ∀ i : Fin 8, ((σ₂ i).val < 4 ↔ i.val < 4) ∧ ((σ₂ i).val < 2 ↔ i.val < 2) ∧
          (¬ i.val < 4 → ((σ₂ i).val < 6 ↔ ¬ i.val < 6)) := by decide +kernel
      obtain ⟨a1, a2, a3⟩ := h1 i
      by_cases hi4 : i.val < 4
      · simp only [eff, a1, a2, hi4, ite_true]
      · simp only [eff, a1, hi4, ite_false, a3 hi4]
        cases v <;> by_cases hi6 : i.val < 6 <;> simp [flip, hi6]
    show UV (s.map σ₂) (eff (σ₂ i) (u, flip v)) = _
    rw [h, ih]
    rfl

open Classical in
/-- The probability that the voters fix the totals x and y. -/
noncomputable def pr (x y : ℝ) : ℝ :=
  DrawnVoters.E (fun _ => (1 : ℝ)) univ fun s : List (Fin 8) =>
    if UV s nn = (some x, some y) then (1 : ℝ) else 0

lemma flip_iff (u : Option ℝ) (x : ℝ) : flip u = some x ↔ u = some (1 / 2 - x) := by
  cases u with
  | none => simp [flip]
  | some r =>
    simp only [flip, Option.map_some, Option.some.injEq]
    constructor <;> intro h <;> linarith

lemma pr_flip₁ (x y : ℝ) : pr x y = pr (1 / 2 - x) y := by
  classical
  unfold pr
  have h := E_perm σ₁ univ fun s : List (Fin 8) => if UV s nn = (some x, some y) then (1 : ℝ) else 0
  rw [image_univ_equiv] at h
  rw [← h]
  congr 1
  funext s
  have h1 : UV (s.map σ₁) nn = (flip (UV s nn).1, (UV s nn).2) := UV_flip₁ s none none
  rw [h1]
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff, Prod.ext_iff]
  exact and_congr (flip_iff _ _) Iff.rfl

lemma pr_flip₂ (x y : ℝ) : pr x y = pr x (1 / 2 - y) := by
  classical
  unfold pr
  have h := E_perm σ₂ univ fun s : List (Fin 8) => if UV s nn = (some x, some y) then (1 : ℝ) else 0
  rw [image_univ_equiv] at h
  rw [← h]
  congr 1
  funext s
  have h1 : UV (s.map σ₂) nn = ((UV s nn).1, flip (UV s nn).2) := UV_flip₂ s none none
  rw [h1]
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff, Prod.ext_iff]
  exact and_congr Iff.rfl (flip_iff _ _)

/-- The values the voters fix, for a sequence with all voters. -/
lemma UV_vals {s : List (Fin 8)} (hs : ∀ i, i ∈ s) : ∃ x y : ℝ, (x = 0 ∨ x = 1 / 2) ∧
    (y = 0 ∨ y = 1 / 2) ∧ UV s nn = (some x, some y) := by
  obtain ⟨h1, h2⟩ := UV_some hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨a1, a2⟩ := UV_adm s nn ⟨by simp [nn, Adm], by simp [nn, Adm]⟩
  exact ⟨x, y, a1 x hx, a2 y hy, Prod.ext hx hy⟩

/-- **The segment stays open with probability 1/4.** -/
theorem pr_half : pr (1 / 2) (1 / 2) = 1 / 4 := by
  classical
  have h1 : pr 0 0 + pr 0 (1 / 2) + pr (1 / 2) 0 + pr (1 / 2) (1 / 2) = 1 := by
    have hadd : ∀ g h : List (Fin 8) → ℝ, DrawnVoters.E (fun _ => (1 : ℝ)) univ g +
        DrawnVoters.E (fun _ => (1 : ℝ)) univ h =
          DrawnVoters.E (fun _ => (1 : ℝ)) (univ : Finset (Fin 8)) fun s => g s + h s := by
      intro g h
      have e1 := DrawnVoters.E_map (LinearMap.fst ℝ ℝ ℝ) (fun _ => (1 : ℝ)) (univ : Finset (Fin 8))
        fun s => (g s, h s)
      have e2 := DrawnVoters.E_map (LinearMap.snd ℝ ℝ ℝ) (fun _ => (1 : ℝ)) (univ : Finset (Fin 8))
        fun s => (g s, h s)
      have e3 := DrawnVoters.E_map (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) (fun _ => (1 : ℝ))
        (univ : Finset (Fin 8)) fun s => (g s, h s)
      rw [LinearMap.add_apply, e1, e2] at e3
      exact e3
    unfold pr
    rw [hadd, hadd, hadd, E_congr_all univ _ (fun _ => 1) fun s hs => ?_]
    · exact DrawnVoters.E_const _ _ _ fun _ _ => one_pos
    · obtain ⟨x, y, hx, hy, h⟩ := UV_vals fun i => hs i (mem_univ i)
      rw [h]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have e1 := pr_flip₁ 0 (1 / 2)
  have e2 := pr_flip₂ (1 / 2) 0
  have e3 := pr_flip₁ 0 0
  norm_num at e1 e2 e3 h1 ⊢
  linarith

end Draw

/-! ### The example -/

section Example

variable [Fintype X] [DecidableEq X] [Nonempty X]

/-- The share of the clones together, as a linear map. -/
def Alin : (Fin 5 ⊕ X → ℝ) →ₗ[ℝ] ℝ := ∑ k, LinearMap.proj (.inr k)

omit [DecidableEq X] [Nonempty X] in
lemma Alin_apply (π : Fin 5 ⊕ X → ℝ) : Alin π = A π := by simp [Alin, A]

open Classical in
/-- **The share of the clones** for any tree with every candidate as a leaf: one
    eighth of the probability that a clone or d comes first among the candidates
    other than e and g. -/
theorem share (t : Tr (Fin 5 ⊕ X)) (ht : ∀ x, x ∈ leaves t) :
    A (ruleT (fun _ => (1 : ℝ)) univ (fun i => classes (prof X i))
      (maxSet (margW (fun _ => 1) (prof X))) t) =
      1 / 8 * CloneOrder.E (CloneOrder.dist t) fun o => if goodFirst o then (1 : ℝ) else 0 := by
  rw [← Alin_apply]
  unfold ruleT
  rw [DrawnVoters.E_map]
  set P := CloneOrder.E (CloneOrder.dist t) fun o => if goodFirst o then (1 : ℝ) else 0
  have h1 : ∀ s : List (Fin 8), (∀ i ∈ (univ : Finset (Fin 8)), i ∈ s) →
      Alin (CloneOrder.E (CloneOrder.dist t) fun o => pick (narrowL (ballotOf o)
        (narrowSeq (s.map fun i => classes (prof X i)) (maxSet (margW (fun _ => 1) (prof X)))))) =
      (1 / 2 * P) * if UV s nn = (some (1 / 2), some (1 / 2)) then (1 : ℝ) else 0 := by
    intro s hs
    obtain ⟨x, y, hx, hy, hxy⟩ := UV_vals fun i => hs i (mem_univ i)
    have hcK : IsCompact (K X (some x) (some y)) := by
      have hc := isCompact_maxSet (margW (fun _ => 1) (prof X))
      obtain ⟨π, hπ⟩ := exists_maxL (margW_skew (fun _ => 1) (prof X))
      have h2 := (narrowSeq_compact (s.map fun i => classes (prof X i)) hc ⟨π, hπ⟩).1
      rw [maxSet_eq] at h2
      have h3 := narrow_voters (X := X) s nn ⟨by simp [nn, Adm], by simp [nn, Adm]⟩
      rw [hxy] at h3
      rwa [show K X none none = K X nn.1 nn.2 from rfl, h3] at h2
    have h3 := narrow_voters (X := X) s nn ⟨by simp [nn, Adm], by simp [nn, Adm]⟩
    rw [hxy] at h3
    rw [maxSet_eq, show K X none none = K X nn.1 nn.2 from rfl, h3, CloneOrder.E_lin, hxy]
    have h4 : CloneOrder.E (CloneOrder.dist t) (fun o =>
        Alin (pick (narrowL (ballotOf o) (K X (some x) (some y))))) =
        CloneOrder.E (CloneOrder.dist t) fun o =>
          (if x = 1 / 2 ∧ y = 1 / 2 then (1 / 2 : ℝ) else 0) • if goodFirst o then (1 : ℝ) else 0 := by
      refine CloneOrder.E_congr fun p hp => ?_
      rw [Alin_apply, pick_A hx hy hcK fun a => (CloneOrder.supp_dist t p hp).mem_iff.2 (ht a)]
      by_cases hxy' : x = 1 / 2 ∧ y = 1 / 2
      · by_cases hg : goodFirst p.2
        · rw [ite_eq_left ⟨hxy'.1, hxy'.2, hg⟩, ite_eq_left hxy', ite_eq_left hg]; simp
        · rw [ite_eq_right fun h => hg h.2.2, ite_eq_right hg]; simp
      · rw [ite_eq_right fun h => hxy' ⟨h.1, h.2.1⟩, ite_eq_right hxy']; simp
    have h5 : ∀ (c : ℝ) (g : List (Fin 5 ⊕ X) → ℝ), CloneOrder.E (CloneOrder.dist t) (fun o => c • g o) =
        c * CloneOrder.E (CloneOrder.dist t) g := fun c g =>
      (CloneOrder.E_lin (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (CloneOrder.dist t) g).symm
    rw [h4, h5]
    have h6 : ((some x, some y) = ((some (1 / 2 : ℝ), some (1 / 2 : ℝ)) : Option ℝ × Option ℝ)) ↔
        (x = 1 / 2 ∧ y = 1 / 2) := by simp
    by_cases hxy' : x = 1 / 2 ∧ y = 1 / 2
    · rw [ite_eq_left hxy', ite_eq_left (h6.2 hxy')]; ring
    · rw [ite_eq_right hxy', ite_eq_right fun h => hxy' (h6.1 h)]; ring
  rw [E_congr_all univ _ _ h1]
  have h7 := DrawnVoters.E_map ((1 / 2 * P) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun _ => (1 : ℝ))
    (univ : Finset (Fin 8)) fun s => if UV s nn = (some (1 / 2), some (1 / 2)) then (1 : ℝ) else 0
  have h8 := pr_half
  unfold pr at h8
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h7
  rw [← h7, h8]
  ring

omit [Nonempty X] in
open Classical in
/-- The probability that a clone or d comes first, in a uniformly random order. -/
lemma good_prob : CloneOrder.E (CloneOrder.dist (unif (Fin 5 ⊕ X)))
    (fun o => if goodFirst o then (1 : ℝ) else 0) =
      ((Fintype.card X : ℝ) + 1) / (Fintype.card X + 3) := by
  have hcT : (univ.filter fun x : Fin 5 ⊕ X => inT x = true).card = Fintype.card X + 3 := by
    rw [card_filter, Fintype.sum_sum_type]
    have : ∑ u : Fin 5, (if inT (.inl u : Fin 5 ⊕ X) = true then 1 else 0) = 3 := by
      have h : (univ.filter fun x : Fin 5 => x.val < 3).card = 3 := by decide
      simpa [inT] using h
    rw [this]
    simp [inT, add_comm]
  have hcG : (univ.filter fun x : Fin 5 ⊕ X => inT x = true ∧ good x = true).card =
      Fintype.card X + 1 := by
    rw [card_filter, Fintype.sum_sum_type]
    have : ∑ u : Fin 5, (if inT (.inl u : Fin 5 ⊕ X) = true ∧ good (.inl u : Fin 5 ⊕ X) = true
        then 1 else 0) = 1 := by
      have h : (univ.filter fun x : Fin 5 => x.val < 3 ∧ x.val = 2).card = 1 := by decide
      simpa [inT, good] using h
    rw [this]
    simp [inT, good, add_comm]
  have hpos : ((Fintype.card X : ℝ) + 3) ≠ 0 := by positivity
  have e1 : CloneOrder.E (CloneOrder.dist (unif (Fin 5 ⊕ X)))
      (fun o => if goodFirst o then (1 : ℝ) else 0) =
      ∑ x ∈ univ.filter (fun x : Fin 5 ⊕ X => inT x = true ∧ good x = true),
        CloneOrder.E (CloneOrder.dist (unif (Fin 5 ⊕ X)))
          fun o => if o.find? inT = some x then (1 : ℝ) else 0 := by
    simp only [E_unif]
    rw [sum_list_comm]
    congr 1
    refine List.map_congr_left fun o _ => ?_
    rw [← mul_sum]
    congr 1
    by_cases hg : goodFirst o
    · obtain ⟨x, hx, hgx⟩ := hg
      have hx' : o.find? inT = some x := hx
      have hxT : inT x = true := List.find?_some hx'
      rw [ite_eq_left (show goodFirst o from ⟨x, hx, hgx⟩)]
      refine Eq.symm ((sum_eq_single x (fun y _ hy => ite_eq_right fun h => hy ?_) fun h => ?_).trans
        (ite_eq_left hx'))
      · rw [hx'] at h; exact (Option.some.inj h).symm
      · exact absurd (mem_filter.2 ⟨mem_univ x, hxT, hgx⟩) h
    · rw [ite_eq_right hg]
      exact (sum_eq_zero fun x hx => ite_eq_right fun h => hg ⟨x, h, (mem_filter.1 hx).2.2⟩).symm
  rw [e1]
  have h2 : ∀ x ∈ univ.filter (fun x : Fin 5 ⊕ X => inT x = true ∧ good x = true),
      CloneOrder.E (CloneOrder.dist (unif (Fin 5 ⊕ X)))
        (fun o => if o.find? inT = some x then (1 : ℝ) else 0) = 1 / ((Fintype.card X : ℝ) + 3) := by
    intro x hx
    have h := first_prob (inT (X := X)) (mem_filter.1 hx).2.1
    rw [hcT] at h
    push_cast at h
    rw [eq_div_iff hpos, mul_comm]
    exact h
  rw [sum_congr rfl h2, sum_const, hcG, nsmul_eq_mul]
  push_cast
  ring

/-- **With a uniformly random order** n clones in the place of a together have
    (n + 1)/(8 (n + 3)): 1/16 for a itself, and 3/40 for two clones. -/
theorem uniform_share : A (ruleT (fun _ => (1 : ℝ)) univ (fun i => classes (prof X i))
    (maxSet (margW (fun _ => 1) (prof X))) (unif (Fin 5 ⊕ X))) =
      ((Fintype.card X : ℝ) + 1) / (8 * (Fintype.card X + 3)) := by
  rw [share _ fun x => ?_, good_prob]
  · have hpos : ((Fintype.card X : ℝ) + 3) ≠ 0 := by positivity
    field_simp
  · rw [unif, CloneOrder.leaves_node, List.flatMap_map]
    simp [leaves]

/-- The two numbers of the note. -/
theorem uniform_example :
    A (ruleT (fun _ => (1 : ℝ)) univ (fun i => classes (prof (Fin 1) i))
      (maxSet (margW (fun _ => 1) (prof (Fin 1)))) (unif (Fin 5 ⊕ Fin 1))) = 1 / 16 ∧
    A (ruleT (fun _ => (1 : ℝ)) univ (fun i => classes (prof (Fin 2) i))
      (maxSet (margW (fun _ => 1) (prof (Fin 2)))) (unif (Fin 5 ⊕ Fin 2))) = 3 / 40 := by
  rw [uniform_share, uniform_share]
  constructor <;> norm_num

/-- The six candidates have no clone sets but the trivial ones. -/
lemma no_clones : ∀ U : Finset (Fin 5 ⊕ Fin 1), (∀ i, ∀ y ∉ U, ∀ a ∈ U, ∀ a' ∈ U,
    Int.sign (prof (Fin 1) i y - prof (Fin 1) i a) = Int.sign (prof (Fin 1) i y - prof (Fin 1) i a')) →
      U.card ≤ 1 ∨ U = univ := by
  unfold prof
  decide +kernel

/-- So their tree of clone sets has all candidates below the root. -/
lemma dec_unif : CloneTree.Dec (prof (Fin 1)) Set.univ (unif (Fin 5 ⊕ Fin 1)) := by
  classical
  have hcl : ∀ U : Set (Fin 5 ⊕ Fin 1), CloneSets.IsCloneSet (prof (Fin 1)) U →
      U.Subsingleton ∨ U = Set.univ := by
    intro U hU
    rcases no_clones U.toFinset fun i y hy a ha a' ha' =>
      hU i y (by simpa using hy) a (by simpa using ha) a' (by simpa using ha') with h | h
    · left
      intro a ha b hb
      exact card_le_one.1 h a (by simpa using ha) b (by simpa using hb)
    · right
      ext x
      have := (Finset.ext_iff.1 h) x
      simpa using this
  have hnt : (Set.univ : Set (Fin 5 ⊕ Fin 1)).Nontrivial := ⟨.inl 0, trivial, .inl 1, trivial, by simp⟩
  have hlt : ∀ x : Fin 5 ⊕ Fin 1, ({x} : Set (Fin 5 ⊕ Fin 1)) ⊂ Set.univ := fun x => by
    refine ⟨Set.subset_univ _, fun h => ?_⟩
    obtain ⟨a, -, b, -, hab⟩ := hnt
    exact hab ((h (Set.mem_univ a)).trans (h (Set.mem_univ b)).symm)
  have hchild : ∀ C : Set (Fin 5 ⊕ Fin 1), CloneSets.IsChild (prof (Fin 1)) Set.univ C ↔ ∃ x, {x} = C := by
    intro C
    constructor
    · intro hC
      obtain ⟨x, hx⟩ := CloneTree.child_nonempty hnt hC
      rcases hcl C hC.1.1 with h | h
      · exact ⟨x, (h.eq_singleton_of_mem hx).symm⟩
      · exact absurd h hC.2.1.ne
    · rintro ⟨x, rfl⟩
      refine ⟨CloneSets.isStrong_singleton _ x, hlt x, fun D hD hxD hDu => ?_⟩
      rcases hcl D hD.1 with h | h
      · exact h.eq_singleton_of_mem (hxD rfl)
      · exact absurd h hDu.ne
  let zs : List (Set (Fin 5 ⊕ Fin 1) × Tr (Fin 5 ⊕ Fin 1)) :=
    (univ : Finset (Fin 5 ⊕ Fin 1)).toList.map fun x => ({x}, .leaf x)
  have e1 : zs.map Prod.snd = (univ : Finset (Fin 5 ⊕ Fin 1)).toList.map .leaf := by
    simp [zs, List.map_map, Function.comp_def]
  have e2 : zs.map Prod.fst = (univ : Finset (Fin 5 ⊕ Fin 1)).toList.map fun x => {x} := by
    simp [zs, List.map_map, Function.comp_def]
  rw [unif, ← e1]
  refine .node Set.univ .perm zs (CloneSets.isStrong_univ _) hnt ⟨?_, fun C => ?_⟩
    (Or.inl fun U hU => ?_) fun z hz => ?_
  · rw [e2]
    exact (nodup_toList _).map Set.singleton_injective
  · rw [e2, hchild]
    simp
  · rcases hcl U hU.1 with h | h
    · rcases U.eq_empty_or_nonempty with h' | ⟨x, hx⟩
      · exact hU.2.2 {.inl 0} ((hchild _).2 ⟨_, rfl⟩) (h' ▸ Set.empty_subset _)
      · exact hU.2.2 {x} ((hchild _).2 ⟨x, rfl⟩) (h.eq_singleton_of_mem hx).subset
    · exact hU.2.1.ne h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    exact .leaf x

omit [Fintype X] [DecidableEq X] [Nonempty X] in
lemma prof_clones : IsClones (prof X) := fun _ _ _ _ => rfl

omit [Fintype X] [DecidableEq X] in
lemma prof_dis : CloneTree.Distinguished (prof X) := by
  refine Or.inr fun v => ?_
  have : ∀ v : Fin 5, ∃ i, lv i v ≠ la i := by decide +kernel
  obtain ⟨i, hi⟩ := this v
  exact ⟨i, Classical.arbitrary X, hi⟩

/-- **With the order along the tree of clone sets** the clones together have 1/16,
    however many there are, as a has alone. -/
theorem tree_share : A (mlRule (fun _ => 1) (prof X)) = 1 / 16 := by
  classical
  -- one clone: the tree has all candidates below the root
  have h1 : A (mlRule (fun _ => 1) (prof (Fin 1))) = 1 / 16 := by
    unfold mlRule
    rw [share _ (leaves_treeOf _).2,
      CloneTree.dec_unique (M := ℝ) (dec_treeOf (prof (Fin 1))) _ dec_unif, good_prob]
    norm_num
  -- the merged profile is the same for every number of clones
  have hm : ∀ {Y : Type _} [Fintype Y] [DecidableEq Y] [Nonempty Y] (k : Y),
      A (mlRule (fun _ => 1) (prof Y)) =
        mlRule (fun _ => 1) (ProfileStrengths.merge (prof Y) k) none := by
    intro Y _ _ _ k
    have h := CloneTreeRules.prop11 (fun _ => (1 : ℝ)) (fun _ => one_pos) (prof_clones (X := Y)) k
      prof_dis
    rw [← h]
    rfl
  have he : ProfileStrengths.merge (prof X) (Classical.arbitrary X) =
      ProfileStrengths.merge (prof (Fin 1)) 0 := by
    funext i a
    cases a <;> rfl
  have h2 := CloneTreeRules.prop11 (fun _ => (1 : ℝ)) (fun _ => one_pos) (prof_clones (X := Fin 1)) 0
    prof_dis
  rw [hm (Classical.arbitrary X), he, ← h2]
  exact h1

end Example

end SixCandidates
