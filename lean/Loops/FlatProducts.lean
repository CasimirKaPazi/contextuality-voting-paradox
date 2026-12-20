/-
  Flat squares in a product of any number of factors: *Flat Squares: What a Product of Loops Keeps*
  (`notes/loops/flat-squares.md`, Section 1, Proposition 2).

  The factors V i have edges E i (any relations), a place gives a point of every factor, and a step changes the
  point of one factor i along an edge. It carries f i s v, with s the place before the step and v the new point;
  the values lie in a commutative group. A path is the list of its moves (i, v). The squares are flat (`Flat`)
  if two steps in different factors have the same sum in either order.

  * `sort`: the moves of some of the factors can be taken first, without changing the sum.
  * `sum_factors`: Proposition 2 (b). The sum along a closed path is the sum, over the factors, of the sums along
    the closed paths that it traces in each, all in the context of the start.
  * `context`: Proposition 2 (a). The total of a closed path in some factors does not change when another factor
    moves.
  * `potential_iff`: Proposition 2 (c). If every place can be reached from every other, f is the difference of a
    function on the places exactly when the total of every closed path in every factor is zero.

  Part (d) is a case of (b).
-/
module

public import Mathlib

@[expose] public section

open Function

namespace FlatProducts

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*} {G : Type*} [AddCommGroup G]

/-- The place reached by the moves. -/
def go (s : ∀ i, V i) : List (Σ i, V i) → ∀ i, V i
  | [] => s
  | x :: l => go (update s x.1 x.2) l

/-- The sum along the moves. -/
def sum (f : ∀ i, (∀ i, V i) → V i → G) (s : ∀ i, V i) : List (Σ i, V i) → G
  | [] => 0
  | x :: l => f x.1 s x.2 + sum f (update s x.1 x.2) l

/-- Every move follows an edge. -/
def Valid (E : ∀ i, V i → V i → Prop) (s : ∀ i, V i) : List (Σ i, V i) → Prop
  | [] => True
  | x :: l => E x.1 (s x.1) x.2 ∧ Valid E (update s x.1 x.2) l

/-- Two steps in different factors have the same sum in either order. -/
def Flat (E : ∀ i, V i → V i → Prop) (f : ∀ i, (∀ i, V i) → V i → G) : Prop :=
  ∀ s i j, i ≠ j → ∀ v w, E i (s i) v → E j (s j) w →
    f i s v + f j (update s i v) w = f j s w + f i (update s j w) v

/-- The moves in the factors of p. -/
def part (p : ι → Bool) (l : List (Σ i, V i)) : List (Σ i, V i) := l.filter fun x => p x.1

variable {E : ∀ i, V i → V i → Prop} {f : ∀ i, (∀ i, V i) → V i → G}

omit [DecidableEq ι] in
lemma part_cons (p : ι → Bool) (x : Σ i, V i) (l : List (Σ i, V i)) :
    part p (x :: l) = if p x.1 then x :: part p l else part p l := by
  unfold part; rw [List.filter_cons]

lemma go_append (s : ∀ i, V i) (l l' : List (Σ i, V i)) : go s (l ++ l') = go (go s l) l' := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => exact ih _

lemma sum_append (s : ∀ i, V i) (l l' : List (Σ i, V i)) :
    sum f s (l ++ l') = sum f s l + sum f (go s l) l' := by
  induction l generalizing s with
  | nil => simp [sum, go]
  | cons x l ih =>
    change f x.1 s x.2 + sum f _ (l ++ l') = f x.1 s x.2 + sum f _ l + _
    rw [ih, add_assoc]; rfl

lemma valid_append (s : ∀ i, V i) (l l' : List (Σ i, V i)) :
    Valid E s (l ++ l') ↔ Valid E s l ∧ Valid E (go s l) l' := by
  induction l generalizing s with
  | nil => simp [Valid, go]
  | cons x l ih =>
    change E x.1 (s x.1) x.2 ∧ Valid E _ (l ++ l') ↔ (E x.1 (s x.1) x.2 ∧ Valid E _ l) ∧ _
    rw [ih, and_assoc]; rfl

/-- The moves in the factors of p lead in these factors where all moves lead, and leave the others in place. -/
lemma go_part (p : ι → Bool) (s : ∀ i, V i) (l : List (Σ i, V i)) (j : ι) :
    go s (part p l) j = if p j then go s l j else s j := by
  -- the point of a factor depends on its start and the moves only
  have congr : ∀ (l : List (Σ i, V i)) (s t : ∀ i, V i), s j = t j → go s l j = go t l j := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
      intro s t h
      refine ih _ _ ?_
      by_cases hj : j = x.1
      · subst hj; simp
      · rw [update_of_ne hj, update_of_ne hj, h]
  induction l generalizing s with
  | nil => simp [part, go]
  | cons x l ih =>
    rw [part_cons]
    by_cases hx : p x.1
    · rw [ite_eq_left hx]
      change go (update s x.1 x.2) (part p l) j = if p j then go (update s x.1 x.2) l j else s j
      rw [ih]
      by_cases hj : p j
      · rw [ite_eq_left hj, ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right hj, update_of_ne fun e => hj (by rw [e]; exact hx)]
    · rw [ite_eq_right hx, ih]
      by_cases hj : p j
      · rw [ite_eq_left hj, ite_eq_left hj]
        exact congr l _ _ (update_of_ne (fun e => hx (by rw [← e]; exact hj)) _ _).symm
      · rw [ite_eq_right hj, ite_eq_right hj]

/-- The moves of a closed path in some of the factors are closed. -/
lemma closed_part (p : ι → Bool) {s : ∀ i, V i} {l : List (Σ i, V i)} (h : go s l = s) :
    go s (part p l) = s := by
  funext j
  rw [go_part, h, ite_self]

/-- A move in another factor does not touch the edges. -/
lemma valid_update {l : List (Σ i, V i)} {j : ι} (hl : ∀ x ∈ l, x.1 ≠ j) (s : ∀ i, V i) (w : V j) :
    Valid E (update s j w) l ↔ Valid E s l := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have hx : x.1 ≠ j := hl x (by simp)
    change E x.1 (update s j w x.1) x.2 ∧ Valid E (update (update s j w) x.1 x.2) l ↔ _
    rw [update_of_ne hx, update_comm hx.symm, ih fun y hy => hl y (by simp [hy])]
    rfl

omit [DecidableEq ι] in
lemma part_mem {p : ι → Bool} {l : List (Σ i, V i)} {x : Σ i, V i} (h : x ∈ part p l) : p x.1 :=
  (List.mem_filter.1 h).2

lemma valid_part (p : ι → Bool) {s : ∀ i, V i} {l : List (Σ i, V i)} (h : Valid E s l) :
    Valid E s (part p l) := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih =>
    rw [part_cons]
    by_cases hx : p x.1
    · rw [ite_eq_left hx]; exact ⟨h.1, ih h.2⟩
    · rw [ite_eq_right hx]
      exact (valid_update (fun y hy e => hx (by rw [← e]; exact part_mem hy)) s x.2).1 (ih h.2)

/-- A step in a factor that the moves l leave alone can be taken before or after them. -/
lemma move (hf : Flat E f) {l : List (Σ i, V i)} {j : ι} (hl : ∀ x ∈ l, x.1 ≠ j) {s : ∀ i, V i} {w : V j}
    (hv : Valid E s l) (hw : E j (s j) w) :
    f j s w + sum f (update s j w) l = sum f s l + f j (go s l) w ∧
      go (update s j w) l = update (go s l) j w ∧ go s l j = s j := by
  induction l generalizing s with
  | nil => simp [sum, go]
  | cons x l ih =>
    have hx : x.1 ≠ j := hl x (by simp)
    have hw' : E j (update s x.1 x.2 j) w := by rw [update_of_ne hx.symm]; exact hw
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => hl y (by simp [hy])) hv.2 hw'
    have hsq := hf s j x.1 hx.symm w x.2 hw hv.1
    refine ⟨?_, ?_, ?_⟩
    · change f j s w + (f x.1 (update s j w) x.2 + sum f (update (update s j w) x.1 x.2) l) =
        f x.1 s x.2 + sum f (update s x.1 x.2) l + f j (go (update s x.1 x.2) l) w
      rw [← add_assoc, hsq, update_comm hx.symm, add_assoc, h1, add_assoc]
    · change go (update (update s j w) x.1 x.2) l = update (go (update s x.1 x.2) l) j w
      rw [update_comm hx.symm, h2]
    · change go (update s x.1 x.2) l j = s j
      rw [h3, update_of_ne hx.symm]

/-- **Sorting**: the moves in the factors of p first, then the others. -/
theorem sort (hf : Flat E f) (p : ι → Bool) {s : ∀ i, V i} {l : List (Σ i, V i)} (hv : Valid E s l) :
    sum f s l = sum f s (part p l) + sum f (go s (part p l)) (part (fun i => !p i) l) := by
  induction l generalizing s with
  | nil => simp [part, sum]
  | cons x l ih =>
    change f x.1 s x.2 + sum f (update s x.1 x.2) l = _
    rw [ih hv.2, part_cons, part_cons]
    by_cases hx : p x.1
    · simp only [hx, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [← add_assoc]; rfl
    · rw [Bool.not_eq_true] at hx
      simp only [hx, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      have hne : ∀ y ∈ part p l, y.1 ≠ x.1 := fun y hy e => by
        have := part_mem hy; rw [e, hx] at this; cases this
      obtain ⟨h1, h2, -⟩ := move hf hne ((valid_update hne s x.2).1 (valid_part p hv.2)) hv.1
      rw [← add_assoc, h1, h2, add_assoc]; rfl

/-- For a closed path the two parts are closed, and each can be taken from the start. -/
lemma split_closed (hf : Flat E f) (p : ι → Bool) {s : ∀ i, V i} {l : List (Σ i, V i)}
    (hv : Valid E s l) (hc : go s l = s) :
    sum f s l = sum f s (part p l) + sum f s (part (fun i => !p i) l) := by
  have h := sort hf p hv
  rwa [closed_part p hc] at h

/-- **Proposition 2 (b).** T contains the factors in which the path moves. -/
theorem sum_factors (hf : Flat E f) {s : ∀ i, V i} {l : List (Σ i, V i)} (hv : Valid E s l)
    (hc : go s l = s) (T : Finset ι) (hT : ∀ x ∈ l, x.1 ∈ T) :
    sum f s l = ∑ i ∈ T, sum f s (part (fun j => decide (j = i)) l) := by
  have key : ∀ T : Finset ι, sum f s l = ∑ i ∈ T, sum f s (part (fun j => decide (j = i)) l) +
      sum f s (part (fun j => decide (j ∉ T)) l) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [part]
    | insert a T ha ih =>
      have e1 : part (fun j => decide (j = a)) (part (fun j => decide (j ∉ T)) l) =
          part (fun j => decide (j = a)) l := by
        unfold part
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases hx : x.1 = a <;> simp [hx, ha]
      have e2 : part (fun j => !decide (j = a)) (part (fun j => decide (j ∉ T)) l) =
          part (fun j => decide (j ∉ insert a T)) l := by
        unfold part
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases hx : x.1 = a <;> simp [hx]
      rw [ih, split_closed hf (fun j => decide (j = a)) (valid_part _ hv) (closed_part _ hc), e1, e2,
        Finset.sum_insert ha]
      abel
  rw [key T]
  have e : part (fun j => decide (j ∉ T)) l = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simp [hT x hx]
  rw [e]; simp [sum]

/-- **Proposition 2 (a)**: a closed path has the same total when a factor in which it does not move takes a
step. -/
theorem context (hf : Flat E f) {s : ∀ i, V i} {l : List (Σ i, V i)} {j : ι} (hl : ∀ x ∈ l, x.1 ≠ j)
    (hv : Valid E s l) (hc : go s l = s) {w : V j} (hw : E j (s j) w) :
    sum f (update s j w) l = sum f s l ∧ go (update s j w) l = update s j w := by
  obtain ⟨h1, h2, -⟩ := move hf hl hv hw
  rw [hc] at h1 h2
  exact ⟨by rw [add_comm (sum f s l)] at h1; exact add_left_cancel h1, h2⟩

/-- The sum of differences along a path. -/
lemma sum_diff {φ : (∀ i, V i) → G} (hφ : ∀ i s v, E i (s i) v → f i s v = φ (update s i v) - φ s)
    {s : ∀ i, V i} {l : List (Σ i, V i)} (hv : Valid E s l) : sum f s l = φ (go s l) - φ s := by
  induction l generalizing s with
  | nil => simp [sum, go]
  | cons x l ih =>
    change f x.1 s x.2 + sum f (update s x.1 x.2) l = φ (go (update s x.1 x.2) l) - φ s
    rw [hφ _ _ _ hv.1, ih hv.2]; abel

/-- **Proposition 2 (c)**, for factors in which every place can be reached from every other. -/
theorem potential_iff (hf : Flat E f) (hcon : ∀ s t : ∀ i, V i, ∃ l, Valid E s l ∧ go s l = t) :
    (∃ φ : (∀ i, V i) → G, ∀ i s v, E i (s i) v → f i s v = φ (update s i v) - φ s) ↔
      ∀ i s l, (∀ x ∈ l, x.1 = i) → Valid E s l → go s l = s → sum f s l = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩ i s l - hv hc
    rw [sum_diff hφ hv, hc, sub_self]
  · intro h
    -- every closed path has the total zero
    have zero : ∀ s l, Valid E s l → go s l = s → sum f s l = 0 := fun s l hv hc => by
      rw [sum_factors hf hv hc (l.map Sigma.fst).toFinset
        fun x hx => List.mem_toFinset.2 (List.mem_map_of_mem hx)]
      exact Finset.sum_eq_zero fun i _ => h i s _ (fun x hx => by simpa using part_mem hx)
        (valid_part _ hv) (closed_part _ hc)
    rcases isEmpty_or_nonempty (∀ i, V i) with hV | ⟨⟨o⟩⟩
    · exact ⟨fun _ => 0, fun i s => (hV.false s).elim⟩
    choose path hpath hend using hcon
    refine ⟨fun t => sum f o (path o t), fun i s v hv => ?_⟩
    -- two paths from o to the same place, closed by one path back
    have h1 := zero o (path o s ++ ⟨i, v⟩ :: path (update s i v) o)
      ((valid_append _ _ _).2 ⟨hpath o s, by rw [hend]; exact ⟨hv, hpath _ _⟩⟩)
      (by rw [go_append, hend]; exact hend _ _)
    have h2 := zero o (path o (update s i v) ++ path (update s i v) o)
      ((valid_append _ _ _).2 ⟨hpath _ _, by rw [hend]; exact hpath _ _⟩)
      (by rw [go_append, hend, hend])
    rw [sum_append, hend] at h1 h2
    change _ + (f i s v + sum f (update s i v) (path (update s i v) o)) = 0 at h1
    dsimp only
    rw [eq_neg_of_add_eq_zero_left h2, eq_sub_iff_add_eq]
    rw [eq_neg_iff_add_eq_zero, ← h1]
    abel

end FlatProducts
