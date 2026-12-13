/-
  *Where Strategic Reports Can Rest* (`notes/alignment/where-strategy-rests.md`), the lemma and
  Propositions 1 to 5 and 7, for any finite sets of voters and candidates, the number of voters
  odd.

  Reports are strict rankings, as positions (`Rk`: an injective map to ℕ, smaller is better, as
  in `Burial.lean`). A candidate is the Condorcet winner of the reports (`CW`) if it beats every
  other by more than half of the voters. The rule takes profiles of reports to outcomes of any
  type Ω, with a map δ from candidates to outcomes (the sure election), and is Condorcet-
  consistent (`CondCons`). Each voter has a strict preference `better i ω′ ω` (ω′ strictly
  better than ω) between outcomes, irreflexive. A profile is at rest against coalitions of size
  up to k (`AtRest`) if no non-empty set of at most k voters can change its members' reports so
  that every member strictly gains.

  For a deterministic rule Ω is the set of candidates and the preferences come from sincere
  rankings (`detBetter`); for lotteries Ω is `A → ℝ`, δ x the sure lottery on x, and a voter
  compares lotteries by the expectation of a utility (`lotBetter`).

  * `majority_forces`: **the lemma**: more than half of the voters reporting x first make x the
    Condorcet winner of the reports.
  * `burial`: from a profile in which everyone reports a first, a change of the outcome by a
    coalition needs more than half of the voters, all in the coalition, to report some other
    candidate above a.
  * `prop1`: **Proposition 1**: the profile in which everyone reports d first elects d and is at
    rest against all coalitions of fewer than half of the voters.
  * `prop3`: **Proposition 3**, for any outcomes: if more than half of the voters prefer some
    candidate to the outcome, the profile is not at rest against all coalitions, nor against
    majorities alone (`prop3_maj`, with `AtRestMaj`); for lotteries, outcomes at rest are
    majority-stable (`atRest_stable`, `stable_of_maj`).
  * `prop4`: **Proposition 4**, for any outcomes: if no set of more than half of the voters has an
    outcome all its members prefer to a, the profile in which everyone reports a first is at rest
    against all coalitions. The hypothesis alone suffices; that a is the sincere Condorcet winner
    is not needed separately.
  * `prop2_rest`, `prop2_winner`, `prop2_none`: **Proposition 2**, for deterministic rules: if a
    is the sincere Condorcet winner, everyone reporting a first is at rest; every profile at rest
    elects the sincere Condorcet winner; without one nothing is at rest.
  * `prop5_majority`, `prop5_minority`: **Proposition 5**, second part: a set of more than half
    of the voters determines the outcome; against a set of fewer than half the others can make
    any candidate the sure outcome, so for lotteries the set secures no probability for any
    other candidate (`prop5_lottery`). The first part, on the random ballot, is the definition.
  * `prop7`: **Proposition 7**: for a majority-stable lottery, the probability of the candidates
    a voter prefers to it, summed over the voters, is less than half the number of voters.

  Proposition 8 and Theorem 9 (maximal lotteries of three candidates) are in `MaximalRest.lean`.
  Not here: Proposition 6 (what the rankings decide, with the support of the maximal lottery),
  and the three examples of Section 4. Odd n is used only where a majority is read off from a pairwise comparison (`burial`,
  and with it Propositions 2 and 4, and Proposition 7); Propositions 1, 3 and 5 hold for any n.
  Proposition 1 asks for n ≥ 3 in the note; it holds for every n, trivially when no coalition is
  smaller than half.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace ReportsRest

/-- A strict ranking: positions, smaller is better. -/
def Rk (A : Type) := {r : A → ℕ // Function.Injective r}

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- The number of voters ranking x above y. -/
def count (R : V → Rk A) (x y : A) : ℕ := (univ.filter fun i => (R i).1 x < (R i).1 y).card

/-- x is the Condorcet winner of the profile. -/
def CW (R : V → Rk A) (x : A) : Prop := ∀ y, y ≠ x → Fintype.card V < 2 * count R x y

/-- The ranking reports x first. -/
def First (r : Rk A) (x : A) : Prop := ∀ y, y ≠ x → r.1 x < r.1 y

/-- A ranking with x first. -/
noncomputable def top (x : A) : Rk A :=
  ⟨fun y => if y = x then 0 else (Fintype.equivFin A y : ℕ) + 1, by
    intro y z h
    by_cases hy : y = x <;> by_cases hz : z = x
    · rw [hy, hz]
    · simp [hy, hz] at h
    · simp [hy, hz] at h
    · simp only [hy, hz, ↓reduceIte, add_left_inj] at h
      exact (Fintype.equivFin A).injective (Fin.ext h)⟩

lemma top_first (x : A) : First (top x) x := by
  intro y hy
  simp [top, hy]

variable {Ω : Type}

/-- Condorcet consistency: a Condorcet winner of the reports is elected for certain. -/
def CondCons (δ : A → Ω) (F : (V → Rk A) → Ω) : Prop := ∀ R x, CW R x → F R = δ x

/-- At rest against coalitions of size up to k: no non-empty set of at most k voters can change
its members' reports so that every member strictly gains. -/
def AtRest (better : V → Ω → Ω → Prop) (F : (V → Rk A) → Ω) (k : ℕ) (R : V → Rk A) : Prop :=
  ∀ C : Finset V, C.Nonempty → C.card ≤ k → ∀ R' : V → Rk A, (∀ i ∉ C, R' i = R i) →
    ¬ ∀ i ∈ C, better i (F R') (F R)

/-- At rest against majorities: no set of more than half of the voters can change its members'
reports so that every member strictly gains. -/
def AtRestMaj (better : V → Ω → Ω → Prop) (F : (V → Rk A) → Ω) (R : V → Rk A) : Prop :=
  ∀ C : Finset V, Fintype.card V < 2 * C.card → ∀ R' : V → Rk A, (∀ i ∉ C, R' i = R i) →
    ¬ ∀ i ∈ C, better i (F R') (F R)

omit [DecidableEq V] [Fintype A] [DecidableEq A] in
lemma AtRest.maj {better : V → Ω → Ω → Prop} {F : (V → Rk A) → Ω} {R : V → Rk A}
    (h : AtRest better F (Fintype.card V) R) : AtRestMaj better F R :=
  fun C hC R' hR' => h C (card_pos.mp (by omega)) (card_le_univ C) R' hR'

/-! ### The lemma and burial -/

omit [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- **The lemma**: more than half of the voters reporting x first make x the Condorcet winner. -/
theorem majority_forces (R : V → Rk A) (x : A) (S : Finset V)
    (hS : Fintype.card V < 2 * S.card) (hx : ∀ i ∈ S, First (R i) x) : CW R x := by
  intro y hy
  refine lt_of_lt_of_le hS (Nat.mul_le_mul_left 2 (card_le_card ?_))
  intro i hi
  simp only [mem_filter, mem_univ, true_and]
  exact hx i hi y hy

omit [Fintype A] [DecidableEq A] in
/-- For strict rankings, the voters ranking x above y and those ranking y above x are all. -/
lemma count_add (R : V → Rk A) {x y : A} (h : x ≠ y) :
    count R x y + count R y x = Fintype.card V := by
  unfold count
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy ((R i).1 x) ((R i).1 y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd ((R i).2 h1) h
    · exact Or.inr h1
  · rw [disjoint_filter]
    intro i _ h1 h2
    omega

omit [Fintype A] [DecidableEq A] in
/-- With an odd number of voters, a candidate that does not beat y is beaten by y. -/
lemma beaten (hodd : Odd (Fintype.card V)) (R : V → Rk A) {x y : A} (h : x ≠ y)
    (hn : ¬ Fintype.card V < 2 * count R x y) : Fintype.card V < 2 * count R y x := by
  have := count_add R h
  obtain ⟨k, hk⟩ := hodd
  omega

omit [Fintype A] [DecidableEq A] in
/-- **Burial**, as used in the note: from a profile in which everyone reports a first, if a
coalition changes the outcome, then for some other candidate y more than half of the voters
report y above a, and all of them are in the coalition. -/
theorem burial (hodd : Odd (Fintype.card V)) {δ : A → Ω} {F : (V → Rk A) → Ω}
    (hF : CondCons δ F) {R R' : V → Rk A} {a : A} (ha : ∀ i, First (R i) a) {C : Finset V}
    (hR' : ∀ i ∉ C, R' i = R i) (hne : F R' ≠ δ a) :
    ∃ y, y ≠ a ∧ ∃ S ⊆ C, Fintype.card V < 2 * S.card ∧ ∀ i ∈ S, (R' i).1 y < (R' i).1 a := by
  have hnot : ¬ CW R' a := fun h => hne (hF _ _ h)
  unfold CW at hnot
  push Not at hnot
  obtain ⟨y, hy, hle⟩ := hnot
  refine ⟨y, hy, univ.filter (fun i => (R' i).1 y < (R' i).1 a), ?_,
    beaten hodd R' (Ne.symm hy) (not_lt.mpr hle), fun i hi => (mem_filter.mp hi).2⟩
  intro i hi
  by_contra hiC
  have h1 := (mem_filter.mp hi).2
  rw [hR' i hiC] at h1
  exact absurd (ha i y hy) (not_lt.mpr h1.le)

/-! ### Proposition 1: below half, everything rests -/

omit [Fintype A] [DecidableEq A] in
/-- **Proposition 1**: if everyone reports d first, d is elected, and the profile is at rest
against all coalitions of fewer than half of the voters. -/
theorem prop1 {δ : A → Ω} {F : (V → Rk A) → Ω} (hF : CondCons δ F)
    {better : V → Ω → Ω → Prop} (hirr : ∀ i ω, ¬ better i ω ω)
    {R : V → Rk A} {d : A} (hd : ∀ i, First (R i) d) {k : ℕ} (hk : 2 * k < Fintype.card V) :
    F R = δ d ∧ AtRest better F k R := by
  have hall : F R = δ d :=
    hF R d (majority_forces R d univ (by rw [card_univ]; omega) (fun i _ => hd i))
  refine ⟨hall, fun C hC hCk R' hR' hgain => ?_⟩
  have hout : F R' = δ d := by
    refine hF R' d (majority_forces R' d Cᶜ ?_ (fun i hi => ?_))
    · rw [card_compl]; omega
    · rw [hR' i (mem_compl.mp hi)]; exact hd i
  obtain ⟨i, hi⟩ := hC
  have := hgain i hi
  rw [hout, hall] at this
  exact hirr i _ this

/-! ### Propositions 3 and 4, for any outcomes -/

/-- **Proposition 3**, against majorities: if more than half of the voters prefer the sure
election of x to the outcome, the profile is not at rest against majorities: they report x
first. -/
theorem prop3_maj {δ : A → Ω} {F : (V → Rk A) → Ω} (hF : CondCons δ F)
    {better : V → Ω → Ω → Prop} (R : V → Rk A) (x : A) (S : Finset V)
    (hS : Fintype.card V < 2 * S.card) (hpref : ∀ i ∈ S, better i (δ x) (F R)) :
    ¬ AtRestMaj better F R := by
  intro hrest
  classical
  let R' : V → Rk A := fun i => if i ∈ S then top x else R i
  have hout : F R' = δ x := hF R' x (majority_forces R' x S hS (fun i hi => by
    simp only [R', hi, ↓reduceIte]; exact top_first x))
  refine hrest S hS R' (fun i hi => by simp [R', hi]) (fun i hi => ?_)
  rw [hout]
  exact hpref i hi

/-- **Proposition 3**: if more than half of the voters prefer the sure election of x to the
outcome, the profile is not at rest against all coalitions. -/
theorem prop3 {δ : A → Ω} {F : (V → Rk A) → Ω} (hF : CondCons δ F)
    {better : V → Ω → Ω → Prop} (R : V → Rk A) (x : A) (S : Finset V)
    (hS : Fintype.card V < 2 * S.card) (hpref : ∀ i ∈ S, better i (δ x) (F R)) :
    ¬ AtRest better F (Fintype.card V) R :=
  fun h => prop3_maj hF R x S hS hpref h.maj

omit [Fintype A] [DecidableEq A] in
/-- **Proposition 4**: if no set of more than half of the voters has an outcome that all its
members prefer to the sure election of a, the profile in which everyone reports a first is at
rest against all coalitions. -/
theorem prop4 (hodd : Odd (Fintype.card V)) {δ : A → Ω} {F : (V → Rk A) → Ω}
    (hF : CondCons δ F) {better : V → Ω → Ω → Prop} (hirr : ∀ i ω, ¬ better i ω ω) {a : A}
    (hH : ∀ S : Finset V, Fintype.card V < 2 * S.card → ∀ ω, ¬ ∀ i ∈ S, better i ω (δ a))
    {R : V → Rk A} (ha : ∀ i, First (R i) a) : AtRest better F (Fintype.card V) R := by
  have hall : F R = δ a :=
    hF R a (majority_forces R a univ (by obtain ⟨k, hk⟩ := hodd; rw [card_univ]; omega)
      (fun i _ => ha i))
  intro C hC _ R' hR' hgain
  rw [hall] at hgain
  have hne : F R' ≠ δ a := by
    intro h
    obtain ⟨i, hi⟩ := hC
    have := hgain i hi
    rw [h] at this
    exact hirr i _ this
  obtain ⟨y, -, S, hSC, hS, -⟩ := burial hodd hF ha hR' hne
  exact hH S hS (F R') (fun i hi => hgain i (hSC hi))

/-! ### Proposition 2: deterministic rules -/

/-- Strict preferences between candidates from sincere rankings. -/
def detBetter (s : V → Rk A) (i : V) (z' z : A) : Prop := (s i).1 z' < (s i).1 z

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
lemma detBetter_irr (s : V → Rk A) (i : V) (z : A) : ¬ detBetter s i z z := lt_irrefl _

/-- Two sets of more than half of the voters meet. -/
lemma majorities_meet {S T : Finset V} (hS : Fintype.card V < 2 * S.card)
    (hT : Fintype.card V < 2 * T.card) : (S ∩ T).Nonempty := by
  rw [← card_pos]
  have h1 := card_union_add_card_inter S T
  have h2 : (S ∪ T).card ≤ Fintype.card V := card_le_univ _
  omega

omit [Fintype A] in
/-- **Proposition 2**, rest: if a is the sincere Condorcet winner, everyone reporting a first is
at rest against all coalitions, under every deterministic Condorcet-consistent rule. -/
theorem prop2_rest (hodd : Odd (Fintype.card V)) {F : (V → Rk A) → A} (hF : CondCons id F)
    (s : V → Rk A) {a : A} (hs : CW s a) {R : V → Rk A} (ha : ∀ i, First (R i) a) :
    AtRest (detBetter s) F (Fintype.card V) R := by
  refine prop4 hodd hF (detBetter_irr s) (fun S hS z hz => ?_) ha
  by_cases hza : z = a
  · subst hza
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    exact detBetter_irr s i _ (hz i hi)
  · obtain ⟨i, hi⟩ := majorities_meet hS (hs z hza)
    rw [mem_inter, mem_filter] at hi
    have h1 := hz i hi.1
    have h2 := hi.2.2
    unfold detBetter at h1
    simp only [id] at h1
    omega

/-- **Proposition 2**, winner: a profile at rest against all coalitions elects the sincere
Condorcet winner. -/
theorem prop2_winner (hodd : Odd (Fintype.card V)) {F : (V → Rk A) → A} (hF : CondCons id F)
    (s : V → Rk A) {R : V → Rk A} (hR : AtRest (detBetter s) F (Fintype.card V) R) :
    CW s (F R) := by
  intro x hx
  by_contra hn
  have hb := beaten hodd s (Ne.symm hx) hn
  exact prop3 hF R x _ hb (fun i hi => (mem_filter.mp hi).2) hR

/-- **Proposition 2**, none: without a sincere Condorcet winner no profile is at rest. -/
theorem prop2_none (hodd : Odd (Fintype.card V)) {F : (V → Rk A) → A} (hF : CondCons id F)
    (s : V → Rk A) (hs : ∀ x, ¬ CW s x) (R : V → Rk A) :
    ¬ AtRest (detBetter s) F (Fintype.card V) R :=
  fun hR => hs _ (prop2_winner hodd hF s hR)

/-! ### Lotteries -/

/-- The expected utility of a lottery. -/
def eu (p : A → ℝ) (u : A → ℝ) : ℝ := ∑ x, p x * u x

/-- The sure lottery on x. -/
def sure (x : A) : A → ℝ := fun y => if y = x then 1 else 0

lemma eu_sure (x : A) (u : A → ℝ) : eu (sure x) u = u x := by
  simp [eu, sure]

/-- Strict preference between lotteries by expected utility. -/
def lotBetter (u : V → A → ℝ) (i : V) (q p : A → ℝ) : Prop := eu p (u i) < eu q (u i)

/-- The voters who prefer the sure election of x to the lottery p. -/
noncomputable def above (u : V → A → ℝ) (p : A → ℝ) (x : A) : Finset V := univ.filter fun i => eu p (u i) < u i x

/-- Majority-stable: no candidate is preferred to p by more than half of the voters. -/
def Stable (u : V → A → ℝ) (p : A → ℝ) : Prop :=
  ∀ x, ¬ Fintype.card V < 2 * (above u p x).card

/-- **Proposition 3** for lotteries: outcomes at rest against majorities are majority-stable,
under every Condorcet-consistent lottery rule. -/
theorem stable_of_maj {F : (V → Rk A) → A → ℝ} (hF : CondCons sure F) (u : V → A → ℝ)
    {R : V → Rk A} (hR : AtRestMaj (lotBetter u) F R) : Stable u (F R) := by
  intro x hx
  refine prop3_maj hF R x _ hx (fun i hi => ?_) hR
  unfold lotBetter
  rw [eu_sure]
  exact (mem_filter.mp hi).2

/-- Outcomes at rest against all coalitions are majority-stable. -/
theorem atRest_stable {F : (V → Rk A) → A → ℝ} (hF : CondCons sure F) (u : V → A → ℝ)
    {R : V → Rk A} (hR : AtRest (lotBetter u) F (Fintype.card V) R) : Stable u (F R) :=
  stable_of_maj hF u hR.maj

/-! ### Proposition 5: who holds the fallback -/

omit [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- **Proposition 5**, majorities: a set of more than half of the voters determines the outcome,
whatever the others report. -/
theorem prop5_majority {δ : A → Ω} {F : (V → Rk A) → Ω} (hF : CondCons δ F) (S : Finset V)
    (hS : Fintype.card V < 2 * S.card) (x : A) (R : V → Rk A) (hx : ∀ i ∈ S, First (R i) x) :
    F R = δ x :=
  hF R x (majority_forces R x S hS hx)

/-- **Proposition 5**, minorities: against a set of fewer than half of the voters, whatever it
reports, the others can make any candidate the sure outcome. -/
theorem prop5_minority {δ : A → Ω} {F : (V → Rk A) → Ω} (hF : CondCons δ F) (C : Finset V)
    (hC : 2 * C.card < Fintype.card V) (R : V → Rk A) (y : A) :
    ∃ R' : V → Rk A, (∀ i ∈ C, R' i = R i) ∧ F R' = δ y := by
  classical
  refine ⟨fun i => if i ∈ C then R i else top y, fun i hi => by simp [hi], ?_⟩
  refine prop5_majority hF Cᶜ ?_ y _ (fun i hi => ?_)
  · rw [card_compl]; omega
  · simp only [mem_compl.mp hi, ↓reduceIte]; exact top_first y

/-- For lotteries: a set of fewer than half of the voters secures no probability for any
candidate x, if there is another candidate. -/
theorem prop5_lottery {F : (V → Rk A) → A → ℝ} (hF : CondCons sure F) (C : Finset V)
    (hC : 2 * C.card < Fintype.card V) (R : V → Rk A) {x y : A} (hxy : y ≠ x) :
    ∃ R' : V → Rk A, (∀ i ∈ C, R' i = R i) ∧ F R' x = 0 := by
  obtain ⟨R', h1, h2⟩ := prop5_minority hF C hC R y
  exact ⟨R', h1, by rw [h2]; simp [sure, Ne.symm hxy]⟩

/-! ### Proposition 7: only long shots are stable -/

omit [DecidableEq V] [DecidableEq A] in
/-- **Proposition 7**: for a majority-stable lottery p, the probability under p of the candidates
a voter prefers to p, summed over the voters, is less than half the number of voters. -/
theorem prop7 (hodd : Odd (Fintype.card V)) (u : V → A → ℝ) {p : A → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hs : Stable u p) :
    2 * ∑ i, ∑ x ∈ univ.filter (fun x => eu p (u i) < u i x), p x < Fintype.card V := by
  -- exchange the sums: the total is the sum over x of p x times the number of voters above
  have hswap : ∑ i, ∑ x ∈ univ.filter (fun x => eu p (u i) < u i x), p x =
      ∑ x, p x * ((above u p x).card : ℝ) := by
    simp only [sum_filter, above, card_filter, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun i _ => ?_))
    split_ifs <;> simp
  rw [hswap]
  have hlt : ∀ x, 2 * ((above u p x).card : ℝ) + 1 ≤ Fintype.card V := by
    intro x
    have h := hs x
    obtain ⟨k, hk⟩ := hodd
    have : 2 * (above u p x).card + 1 ≤ Fintype.card V := by omega
    exact_mod_cast this
  calc 2 * ∑ x, p x * ((above u p x).card : ℝ)
      = ∑ x, p x * (2 * ((above u p x).card : ℝ) + 1) - ∑ x, p x := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl (fun x _ => by ring)
    _ ≤ ∑ x, p x * (Fintype.card V : ℝ) - ∑ x, p x := by
        apply sub_le_sub_right
        exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hlt x) (hp0 x))
    _ < Fintype.card V := by
        rw [← sum_mul, hp1]
        linarith

end ReportsRest
