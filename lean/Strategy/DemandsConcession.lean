/-
  Theorem C of the working note *A tight form without a rational diagonal*
  (`notes/strategy/tight-form-without-rational-diagonal.md`, Section 5a; cited in *Walls and Strategy*,
  "More outcomes" after Proposition 5‴): the form of demands and one concession, for any number of
  outcomes, in the frame of `TwoPlayer.lean`.

  The outcomes are `Option X` for a finite linearly ordered set X, with `none` as the fallback c.
  A strategy (`St`) is a pair (Z, y) of a finite set Z of X, the demands, and y in `Option X` not
  in Z, the concession (`none` for no concession); the acceptable outcomes are Z and y if y is in
  X (`acc`). Both players have the same strategies, and the outcome (`out`) is the least shared
  demand if there is one, otherwise the single outcome acceptable to both if there is exactly one,
  otherwise c. The form is symmetric (`out_comm`), so the transpose is the form itself.

  * `veto_row`, `veto_col`: the line of (∅, none) is constant c, for both players; with it the
    form has a common veto and is tight (`tight`), and nobody forces a set of outcomes without c
    (`forces1_none`, `forces2_none`); every outcome occurs (`occurs`).
  * Steps (a), (b), (c) of the proof: a row holds only its demands, its concession and c
    (`step_a`); where a row (Z, y) holds y, the column accepts no demand of the row (`step_b`);
    the row (Z, y) holds y (`step_c`).
  * `strictNash1`: **Theorem C** for player 1: for utilities u (own) and v (opponent's), v
    injective, let y be an outcome the opponent likes best among c and the outcomes the player
    prefers to c, and Z the set of outcomes the player prefers to y. Then (Z, y) is a strict Nash
    strategy. `strictNash2`: the same for player 2, by the symmetry of the form.
  * `no_diagonal1`, `no_diagonal2`: neither player admits a rational diagonal.
  * `ultimatum`: "t or nothing". With t the player's favourite it is a strict Nash strategy if the
    opponent prefers t to c (`ultimatum_strict`), the strategy of Theorem C when nothing is preferred
    to t (`thmStrat_top`); two of them end at c (`ultimatum_clash`). If the opponent prefers c to t it
    is refuted exactly when the player prefers another outcome to c as well (`ultimatum_refuted_iff`).

  Remarks. The player's own utility need not be injective: only the opponent's is used, to read
  the opponent's best replies to the row as the cells holding y. Nothing requires at least two
  outcomes in X; the note asks for two so that the form is of interest (with X of one outcome it
  has two outcomes in all). Lean takes every pair (Z, y) with y outside Z as a strategy, the duplicates
  that the note's count of the reduced form removes included; duplicates do not change strict
  Nash strategies.
-/

module

public import Strategy.TwoPlayer

@[expose] public section

open Finset NonTight TwoPlayer

namespace DemandsConcession

variable {X : Type} [LinearOrder X]

/-- A strategy: demands Z and a concession y outside Z (`none` for no concession). -/
def St (X : Type) [LinearOrder X] := {s : Finset X × Option X // ∀ x, s.2 = some x → x ∉ s.1}

/-- The demands. -/
def St.Z (s : St X) : Finset X := s.1.1

/-- The concession. -/
def St.y (s : St X) : Option X := s.1.2

/-- The acceptable outcomes: the demands, and the concession if it is an outcome of X. -/
def acc (s : St X) : Finset X := s.Z ∪ s.y.toFinset

/-- The single element of a set with exactly one element, else c. -/
def pick (E : Finset X) : Option X :=
  if h : E.card = 1 then some (E.min' (card_pos.mp (by omega))) else none

lemma pick_eq_some {E : Finset X} {x : X} : pick E = some x ↔ E = {x} := by
  unfold pick
  split_ifs with h
  · obtain ⟨w, rfl⟩ := card_eq_one.mp h
    simp [eq_comm]
  · simp only [false_iff]
    rintro rfl
    simp at h

lemma pick_eq_none {E : Finset X} : pick E = none ↔ E.card ≠ 1 := by
  unfold pick
  split_ifs with h <;> simp [h]

/-- The outcome: the least shared demand; otherwise the single outcome acceptable to both, if
there is exactly one; otherwise c. -/
def out (s t : St X) : Option X :=
  if h : (s.Z ∩ t.Z).Nonempty then some ((s.Z ∩ t.Z).min' h) else pick (acc s ∩ acc t)

/-- The form is symmetric: exchanging the players transposes it. -/
theorem out_comm (s t : St X) : out s t = out t s := by
  unfold out
  simp only [inter_comm s.Z t.Z, inter_comm (acc s) (acc t)]

theorem transpose_eq : transpose (out (X := X)) = out := by
  funext t s
  exact out_comm s t

/-- The strategy without demands and without concession. -/
def nothing : St X := ⟨(∅, none), fun _ h => by simp at h⟩

lemma acc_nothing : acc (nothing : St X) = ∅ := by
  simp [acc, nothing, St.Z, St.y]

/-- **The veto**: against (∅, none) the outcome is c. -/
theorem veto_col (s : St X) : out s nothing = none := by
  unfold out
  rw [acc_nothing, inter_empty, pick_eq_none.mpr (by simp)]
  simp [nothing, St.Z]

theorem veto_row (t : St X) : out nothing t = none := by
  rw [out_comm, veto_col]

/-- The common veto makes the form tight. -/
theorem tight : Tight (out (X := X)) :=
  tight_of_common_veto out none nothing veto_row nothing veto_col

/-- Nobody forces a set of outcomes without c. -/
theorem forces1_none {S : Option X → Bool} (h : Forces1 out S) : S none = true := by
  obtain ⟨a, ha⟩ := h
  simpa [veto_col] using ha nothing

theorem forces2_none {S : Option X → Bool} (h : Forces2 out S) : S none = true := by
  obtain ⟨b, hb⟩ := h
  simpa [veto_row] using hb nothing

/-- The strategy that demands x alone. -/
def only (x : X) : St X := ⟨({x}, none), fun _ h => by simp at h⟩

/-- Every outcome occurs. -/
theorem occurs (o : Option X) : ∃ s t : St X, out s t = o := by
  cases o with
  | none => exact ⟨nothing, nothing, veto_col _⟩
  | some x =>
    refine ⟨only x, only x, ?_⟩
    have key : ∀ (E : Finset X) (h : E.Nonempty), E = {x} → E.min' h = x := by
      rintro E h rfl; simp
    have : (only x).Z ∩ (only x).Z = {x} := by simp [only, St.Z]
    have hne : ((only x).Z ∩ (only x).Z).Nonempty := by rw [this]; exact singleton_nonempty x
    unfold out
    simp only [hne, ↓reduceDIte, key _ hne this]

/-! ### The three steps of the proof -/

lemma mem_acc_of_Z {s : St X} {x : X} (h : x ∈ s.Z) : x ∈ acc s := mem_union_left _ h

/-- **(a)**: a cell of the row (Z, y) holds a demand of the row, its concession, or c; and
what it holds besides c is acceptable to the row. -/
theorem step_a (s t : St X) (x : X) (h : out s t = some x) : x ∈ acc s ∧ x ∈ acc t := by
  unfold out at h
  split_ifs at h with h1
  · cases h
    have := (s.Z ∩ t.Z).min'_mem h1
    rw [mem_inter] at this
    exact ⟨mem_acc_of_Z this.1, mem_acc_of_Z this.2⟩
  · have hE := pick_eq_some.mp h
    have : x ∈ acc s ∩ acc t := by rw [hE]; exact mem_singleton_self x
    exact mem_inter.mp this

theorem step_a' (s t : St X) (x : X) (h : out s t = some x) : x ∈ s.Z ∨ s.y = some x := by
  have := (step_a s t x h).1
  simp only [acc, mem_union, Option.mem_toFinset, Option.mem_def] at this
  exact this

/-- **(b)**: where the row (Z, y) holds y, the column accepts no demand of the row. -/
theorem step_b (s t : St X) (h : out s t = s.y) : ∀ z ∈ s.Z, z ∉ acc t := by
  intro z hz hzt
  have hD : ¬ (s.Z ∩ t.Z).Nonempty := by
    intro hD
    unfold out at h
    simp only [hD, ↓reduceDIte] at h
    have hm := mem_inter.mp ((s.Z ∩ t.Z).min'_mem hD)
    exact s.2 _ h.symm hm.1
  have hzE : z ∈ acc s ∩ acc t := mem_inter.mpr ⟨mem_acc_of_Z hz, hzt⟩
  cases hy : s.y with
  | some x =>
    rw [hy] at h
    unfold out at h
    simp only [hD, ↓reduceDIte] at h
    rw [pick_eq_some.mp h, mem_singleton] at hzE
    exact s.2 _ hy (hzE ▸ hz)
  | none =>
    rw [hy] at h
    unfold out at h
    simp only [hD, ↓reduceDIte] at h
    have hE := pick_eq_none.mp h
    -- the acceptable set of the row is its demands; the common part lies in the column's concession
    have hsub : acc s ∩ acc t ⊆ t.y.toFinset := by
      intro w hw
      rw [mem_inter] at hw
      have hws : w ∈ s.Z := by
        simpa [acc, hy] using hw.1
      rcases mem_union.mp hw.2 with hwt | hwt
      · exact absurd ⟨w, mem_inter.mpr ⟨hws, hwt⟩⟩ hD
      · exact hwt
    have hle : (acc s ∩ acc t).card ≤ 1 :=
      (card_le_card hsub).trans (by cases t.y <;> simp)
    have hpos : 0 < (acc s ∩ acc t).card := card_pos.mpr ⟨z, hzE⟩
    omega

/-- **(c)**: the row (Z, y) holds y. -/
theorem step_c (s : St X) : ∃ t, out s t = s.y := by
  cases hy : s.y with
  | none => exact ⟨nothing, veto_col s⟩
  | some x =>
    refine ⟨only x, ?_⟩
    have hx : x ∉ s.Z := s.2 x hy
    have hD : s.Z ∩ (only x).Z = ∅ := by
      ext w
      simp only [only, St.Z, mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hw rfl
      exact hx hw
    have hE : acc s ∩ acc (only x) = {x} := by
      ext w
      constructor
      · intro h
        simpa [acc, only, St.Z, St.y] using (mem_inter.mp h).2
      · intro hw
        rw [mem_singleton] at hw
        subst hw
        refine mem_inter.mpr ⟨?_, ?_⟩
        · simp [acc, hy]
        · simp [acc, only, St.Z]
    unfold out
    have hD' : ¬ (s.Z ∩ (only x).Z).Nonempty := by rw [hD]; exact not_nonempty_empty
    simp only [hD', ↓reduceDIte]
    exact pick_eq_some.mpr hE

/-! ### Theorem C -/

/-- The candidates for the concession: c and the outcomes the player prefers to c. -/
def cands [Fintype X] (u : Option X → ℕ) : Finset (Option X) :=
  insert none ((univ.filter (fun x => u none < u (some x))).image some)

/-- The strategy of Theorem C for a concession y: demand everything preferred to y, concede y. -/
def thmStrat [Fintype X] (u : Option X → ℕ) (y : Option X) : St X :=
  ⟨(univ.filter (fun x => u y < u (some x)), y), fun x hx => by
    simp only at hx
    subst hx
    simp⟩

/-- **Theorem C** for player 1: if y is the opponent's favourite among c and the outcomes the
player prefers to c, the strategy demanding everything the player prefers to y and conceding y
is a strict Nash strategy. -/
theorem strictNash1 [Fintype X] (u v : Option X → ℕ) (hv : Injective v) {y : Option X} (hy : y ∈ cands u)
    (hmax : ∀ w ∈ cands u, v w ≤ v y) : StrictNash1 out u v (thmStrat u y) := by
  set a := thmStrat u y with ha
  have haZ : ∀ z, z ∈ a.Z ↔ u y < u (some z) := fun z => by simp [a, thmStrat, St.Z]
  have hay : a.y = y := rfl
  -- the player likes y at least as well as c
  have hyc : u none ≤ u y := by
    simp only [cands, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · exact le_rfl
    · exact hx.le
  -- every cell of the row is worth at most v y to the opponent
  have hrow : ∀ b, v (out a b) ≤ v y := by
    intro b
    cases hb : out a b with
    | none => exact hmax _ (mem_insert_self _ _)
    | some x =>
      rcases step_a' a b x hb with hx | hx
      · apply hmax
        simp only [cands, mem_insert, mem_image, mem_filter, mem_univ, true_and]
        exact Or.inr ⟨x, lt_of_le_of_lt hyc ((haZ x).mp hx), rfl⟩
      · rw [hay] at hx; rw [hx]
  obtain ⟨b0, hb0⟩ := step_c a
  intro b hb a'
  -- a best reply of the opponent puts the cell at y
  have hby : out a b = y := by
    apply hv
    have h0 := hb b0
    rw [hb0] at h0
    exact le_antisymm (hrow b) h0
  rw [hby]
  have hnone := step_b a b (by rw [hby]; rfl)
  cases hc : out a' b with
  | none => exact hyc
  | some w =>
    have hw : w ∈ acc b := (step_a a' b w hc).2
    by_contra hlt
    exact hnone w ((haZ w).mpr (not_le.mp hlt)) hw

/-- A concession as in Theorem C exists. -/
theorem exists_best [Fintype X] (u v : Option X → ℕ) : ∃ y ∈ cands u, ∀ w ∈ cands u, v w ≤ v y :=
  exists_max_image _ v ⟨none, mem_insert_self _ _⟩

/-- **Theorem C** for player 2, by the symmetry of the form. -/
theorem strictNash2 [Fintype X] (u v : Option X → ℕ) (hu : Injective u) {y : Option X} (hy : y ∈ cands v)
    (hmax : ∀ w ∈ cands v, u w ≤ u y) : StrictNash2 out u v (thmStrat v y) := by
  rw [strictNash2_iff, transpose_eq]
  exact strictNash1 v u hu hy hmax

/-- Player 1 admits no rational diagonal. -/
theorem no_diagonal1 [Fintype X] : ¬ RationalDiagonal1 (out (X := X)) := by
  rw [not_rd1_iff]
  intro u v _ hv
  obtain ⟨y, hy, hmax⟩ := exists_best u v
  exact ⟨_, strictNash1 u v hv hy hmax⟩

/-- Player 2 admits no rational diagonal. -/
theorem no_diagonal2 [Fintype X] : ¬ RationalDiagonal2 (out (X := X)) := by
  rw [not_rd2_iff]
  intro u v hu _
  obtain ⟨y, hy, hmax⟩ := exists_best v u
  exact ⟨_, strictNash2 u v hu hy hmax⟩

/-! ### Ultimatums -/

/-- "t or nothing": no demand, and t conceded. -/
def ultimatum (t : X) : St X := ⟨(∅, some t), fun _ _ => notMem_empty _⟩

/-- Its line shows only t and c. -/
theorem ultimatum_line (t : X) (b : St X) :
    out (ultimatum t) b = none ∨ out (ultimatum t) b = some t := by
  cases h : out (ultimatum t) b with
  | none => exact Or.inl rfl
  | some x =>
    rcases step_a' _ b x h with h1 | h1
    · exact absurd h1 (notMem_empty x)
    · exact Or.inr h1.symm

/-- It is the strategy that Theorem C names for a player who conceals the outcomes between t and c: with t
on top, the concession t goes with no demand. -/
theorem thmStrat_top [Fintype X] {u : Option X → ℕ} {t : X} (ht : ∀ o, u o ≤ u (some t)) :
    thmStrat u (some t) = ultimatum t := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact filter_eq_empty_iff.2 fun x _ => not_lt.2 (ht (some x))

/-- **The ultimatum is safe** if t is the player's favourite and the opponent prefers t to c. -/
theorem ultimatum_strict {u v : Option X → ℕ} {t : X} (ht : ∀ o, u o ≤ u (some t))
    (hv : v none < v (some t)) : StrictNash1 out u v (ultimatum t) := by
  obtain ⟨b₀, hb₀⟩ := step_c (ultimatum t)
  intro b hb a
  rcases ultimatum_line t b with h | h
  · have := hb b₀
    rw [hb₀, h] at this
    exact absurd hv (not_lt.2 this)
  · rw [h]; exact ht _

/-- Two ultimatums for different outcomes end at c. -/
theorem ultimatum_clash {t t' : X} (h : t ≠ t') : out (ultimatum t) (ultimatum t') = none := by
  rcases ultimatum_line t (ultimatum t') with h1 | h1
  · exact h1
  · rcases ultimatum_line t' (ultimatum t) with h2 | h2 <;> rw [out_comm, h1] at h2
    · cases h2
    · exact absurd (Option.some.inj h2) h

lemma out_only_self (x : X) : out (only x) (only x) = some x := by
  obtain ⟨b, hb⟩ := step_c (ultimatum x)
  have hne : ((only x).Z ∩ (only x).Z).Nonempty := ⟨x, by simp [only, St.Z]⟩
  unfold out
  rw [dite_eq_left hne]
  simp [only, St.Z]

/-- **If the opponent prefers c to t, the ultimatum is refuted exactly when the player prefers another outcome
to c as well.** An opponent who demands only such an outcome x gets c from the ultimatum, where the player
could have had x. Without such an outcome the player loses nothing by it. -/
theorem ultimatum_refuted_iff {u v : Option X → ℕ} {t : X} (ht : ∀ o, u o ≤ u (some t))
    (hv : v (some t) < v none) :
    ¬ StrictNash1 out u v (ultimatum t) ↔ ∃ x, x ≠ t ∧ u none < u (some x) := by
  have best : ∀ b, out (ultimatum t) b = none → BR2 out v (ultimatum t) b := fun b hb b' => by
    rw [hb]
    rcases ultimatum_line t b' with h | h <;> rw [h]
    exact hv.le
  constructor
  · intro hn
    by_contra hx
    push Not at hx
    refine hn fun b hb a => ?_
    rcases ultimatum_line t b with h | h
    · rw [h]
      cases hc : out a b with
      | none => exact le_rfl
      | some x =>
        refine hx x fun hxt => ?_
        subst hxt
        -- the opponent accepts x, demanded or conceded, and then the ultimatum reaches it
        have hxb : x ∈ acc b := (step_a a b x hc).2
        have hD : ¬ ((ultimatum x).Z ∩ b.Z).Nonempty := by
          rw [show (ultimatum x).Z = ∅ from rfl, empty_inter]; exact not_nonempty_empty
        have hE : acc (ultimatum x) ∩ acc b = {x} := by
          have : acc (ultimatum x) = {x} := by simp [acc, ultimatum, St.Z, St.y]
          rw [this]; exact inter_eq_left.2 (singleton_subset_iff.2 hxb)
        unfold out at h
        rw [dite_eq_right hD, pick_eq_some.2 hE] at h
        cases h
    · rw [h]; exact ht _
  · rintro ⟨x, hxt, hx⟩ hs
    have h : out (ultimatum t) (only x) = none := by
      rcases ultimatum_line t (only x) with h | h
      · exact h
      · have := (step_a _ _ t h).2
        simp only [acc, only, St.Z, St.y, mem_union, mem_singleton, Option.toFinset_none,
          notMem_empty, or_false] at this
        exact absurd this.symm hxt
    have := hs (only x) (best _ h) (only x)
    rw [h, out_only_self] at this
    exact absurd hx (not_lt.2 this)

end DemandsConcession
