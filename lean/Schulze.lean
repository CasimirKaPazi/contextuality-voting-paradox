/-
  Proposition 20 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 9): the Schulze
  method, on margin matrices.

  Setting. Candidates form a finite type α, and d gives every ordered pair
  of different candidates a strength in a linear order S: a margin in ℤ,
  or, for the voters voting again, the list of margins compared in
  lexicographic order. The Schulze method compares strongest paths. Rather
  than the strength of the strongest path as a number, the file uses the
  relation "u reaches v at level s" (`Reach d s u v`): there is a path from
  u to v of distinct consecutive candidates whose every step has strength
  at least s. Then u has a stronger path to v than v has back (`Beats d u
  v`) when some level s has u reaching v and v not reaching u, and the
  winners (`Winner d u`) are the candidates no one beats. This is the
  comparison of the strongest paths, since there are finitely many paths.
  Every path counts, also through steps of negative margin; for
  skew-symmetric margins this compares as the note's convention (0 when
  there is no path of positive margins) does.

  * `beats_trans`: "has a stronger path to it than back" is transitive for
    strengths in any linear order (Schulze 2011); it is irreflexive
    (`beats_irrefl`), so a nonempty finite set of candidates has a member
    that no member beats (`exists_unbeaten`).

  Condition 1′. The candidates of p are `Option O`, with x = `none`; those
  of p′ are `O ⊕ X`, with x replaced by the nonempty finite set of clones
  X. The strengths are as in `ClonesMaximal.CloneMargins`: between
  outsiders as before, and from or to a clone as from or to x
  (`CloneStrengths`); among the clones anything.
  * `reach_clone_iff`: if the merge `proj` of u and v (a clone to x)
    differ, u reaches v at level s in p′ exactly when the merges do in p.
    A path through the clones is shortened at the first and the last clone
    on it, as in the note; a path of p is lifted with x as one clone.
  * `beats_clone_iff`: the same for "has a stronger path than back".
  * `prop20_outsider`: an outsider is a winner of p′ exactly when it is a
    winner of p.
  * `prop20_member`: a clone is a winner of p′ exactly when x is a winner
    of p and no clone beats it; and some clone is a winner exactly when x
    is one (`prop20_some_member`, through `exists_unbeaten`).
  The strengths of the clones against the outsiders are asked to be equal
  to those of x. With lists, the note has them equal up to entries of a
  ballot that occurs twice, which change no comparison; that step is not
  formalised here, nor are the stages at which the lists grow, the last
  ballot drawn along the tree of clone sets, or the rule on profiles.

  Condition 2′, after Schulze (2011): with margins in ℤ (`ballot f`, the
  margins of a strict ranking given by an injective map f into a linear
  order, smaller is better).
  * `prop20_one_ballot`: if a is a winner, there is a strict ranking r (an
    injective map into ℕ) with a first such that a beats every other
    candidate once r is added: a is the single winner
    (`prop20_single_winner`). The ranking of the
    note puts a first and the others by the strength of their strongest
    path to a, largest first, with ties broken so that every candidate
    comes below the one before it on a strongest path from a. In place of
    the tree of strongest paths, ties are broken here by the strength of
    the strongest path from a, largest first, and then by the least number
    of steps of such a path (`key`); the note's argument that the two
    demands agree then gives each candidate a predecessor on a strongest
    path that r ranks above it (`exists_pred`).
  Skew-symmetry of the margins is not needed for this.
-/

module

public import Mathlib

@[expose] public section

namespace Schulze

open Relation

/-! ### Paths, levels and winners -/

section Basic

variable {α S : Type*} [LinearOrder S]

/-- A step from u to v at level s. -/
def Step (d : α → α → S) (s : S) (u v : α) : Prop := u ≠ v ∧ s ≤ d u v

/-- u reaches v at level s: a path of steps of strength at least s. -/
def Reach (d : α → α → S) (s : S) : α → α → Prop := TransGen (Step d s)

/-- u has a stronger path to v than v has back. -/
def Beats (d : α → α → S) (u v : α) : Prop := ∃ s, Reach d s u v ∧ ¬ Reach d s v u

/-- A Schulze winner: no candidate beats it. -/
def Winner (d : α → α → S) (u : α) : Prop := ∀ v, ¬ Beats d v u

lemma reach_mono {d : α → α → S} {s t : S} (hst : s ≤ t) {u v : α} (h : Reach d t u v) :
    Reach d s u v := by
  induction h with
  | single h => exact TransGen.single ⟨h.1, hst.trans h.2⟩
  | tail _ h ih => exact TransGen.tail ih ⟨h.1, hst.trans h.2⟩

lemma reach_trans {d : α → α → S} {s : S} {u v w : α} (h₁ : Reach d s u v)
    (h₂ : Reach d s v w) : Reach d s u w :=
  TransGen.trans h₁ h₂

lemma beats_irrefl (d : α → α → S) (u : α) : ¬ Beats d u u := fun ⟨_, h, h'⟩ => h' h

/-- "Has a stronger path to it than back" is transitive (Schulze 2011). -/
theorem beats_trans {d : α → α → S} {u v w : α} (h₁ : Beats d u v) (h₂ : Beats d v w) :
    Beats d u w := by
  obtain ⟨s, huv, hvu⟩ := h₁
  obtain ⟨t, hvw, hwv⟩ := h₂
  refine ⟨min s t, reach_trans (reach_mono (min_le_left _ _) huv)
    (reach_mono (min_le_right _ _) hvw), fun hwu => ?_⟩
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst] at hwu
    exact hvu (reach_trans (reach_mono hst hvw) hwu)
  · rw [min_eq_right hts] at hwu
    exact hwv (reach_trans hwu (reach_mono hts huv))

/-- A nonempty finite set of candidates has a member that no member
    beats. -/
theorem exists_unbeaten (d : α → α → S) (T : Finset α) (hT : T.Nonempty) :
    ∃ u ∈ T, ∀ v ∈ T, ¬ Beats d v u := by
  classical
  by_contra hcon
  push Not at hcon
  -- every member is beaten by a member: follow the chain back
  choose! g hgT hg using hcon
  have hit : ∀ n, ∀ u ∈ T, (g^[n + 1] u) ∈ T ∧ Beats d (g^[n + 1] u) u := by
    intro n
    induction n with
    | zero => intro u hu; exact ⟨by simpa using hgT u hu, by simpa using hg u hu⟩
    | succ n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact hgT _ h1
      · rw [Function.iterate_succ_apply']; exact beats_trans (hg _ h1) h2
  obtain ⟨u, hu⟩ := hT
  -- the iterates stay in T, so two of them agree
  have hmaps : ∀ n, g^[n] u ∈ T := by
    intro n
    cases n with
    | zero => simpa using hu
    | succ n => exact (hit n u hu).1
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ g^[i] u = g^[j] u := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun n : Fin (T.card + 1) => (⟨g^[n] u, hmaps n⟩ : T)) := by
      intro a b hab
      simp only [Subtype.mk.injEq] at hab
      rcases lt_trichotomy (a : ℕ) b with h' | h' | h'
      · exact absurd hab (h _ _ h')
      · exact Fin.ext h'
      · exact absurd hab.symm (h _ _ h')
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  have hb := (hit (j - i - 1) (g^[i] u) (hmaps i)).2
  rw [← Function.iterate_add_apply, show j - i - 1 + 1 + i = j by omega, ← heq] at hb
  exact beats_irrefl d _ hb

end Basic

/-! ### Condition 1′: clones -/

section Clones

variable {O X S : Type*} [LinearOrder S]

/-- The merge: a clone becomes x. -/
def proj : O ⊕ X → Option O
  | .inl u => some u
  | .inr _ => none

/-- Lift with x as the clone k. -/
def lift (k : X) : Option O → O ⊕ X
  | some u => .inl u
  | none => .inr k

@[simp] lemma proj_lift (k : X) (a : Option O) : proj (lift k a) = a := by
  cases a <;> rfl

/-- The strengths of p′ come from those of p, with the clones having the
    strengths of x against every outsider. -/
structure CloneStrengths (d : Option O → Option O → S) (d' : O ⊕ X → O ⊕ X → S) : Prop where
  out_out : ∀ u v, d' (.inl u) (.inl v) = d (some u) (some v)
  out_cl : ∀ u k, d' (.inl u) (.inr k) = d (some u) none
  cl_out : ∀ k u, d' (.inr k) (.inl u) = d none (some u)

variable {d : Option O → Option O → S} {d' : O ⊕ X → O ⊕ X → S}

omit [LinearOrder S] in
/-- A step whose ends do not merge keeps its strength. -/
lemma CloneStrengths.step {hc : CloneStrengths d d'} {u v : O ⊕ X} (h : proj u ≠ proj v) :
    d' u v = d (proj u) (proj v) := by
  rcases u with u | k <;> rcases v with v | l
  · exact hc.out_out u v
  · exact hc.out_cl u l
  · exact hc.cl_out k v
  · exact absurd rfl h

/-- A path of p′ between candidates that do not merge gives a path of p
    between their merges. -/
lemma reach_proj (hc : CloneStrengths d d') {s : S} {u v : O ⊕ X} (h : Reach d' s u v)
    (huv : proj u ≠ proj v) : Reach d s (proj u) (proj v) := by
  induction h with
  | single hst =>
    exact TransGen.single ⟨huv, (hc.step huv) ▸ hst.2⟩
  | @tail w v _ hwv ih =>
    by_cases hw : proj w = proj v
    · exact hw ▸ ih (hw ▸ huv)
    · have hstep : Step d s (proj w) (proj v) := ⟨hw, (hc.step hw) ▸ hwv.2⟩
      by_cases huw : proj u = proj w
      · exact huw ▸ TransGen.single hstep
      · exact TransGen.tail (ih huw) hstep

/-- A path of p lifts to p′, with x as the clone k. -/
lemma reach_lift (hc : CloneStrengths d d') (k : X) {s : S} {a b : Option O}
    (h : Reach d s a b) : Reach d' s (lift k a) (lift k b) := by
  have hstep : ∀ {a b}, Step d s a b → Step d' s (lift k a) (lift k b) := by
    intro a b hab
    have hne : proj (lift k a) ≠ proj (lift k b) := by simpa using hab.1
    refine ⟨fun e => hne (congrArg proj e), ?_⟩
    rw [hc.step hne]
    simpa using hab.2
  induction h with
  | single hab => exact TransGen.single (hstep hab)
  | tail _ hab ih => exact TransGen.tail ih (hstep hab)

/-- Reaching between candidates that do not merge is the same in p′ and
    in p. -/
theorem reach_clone_iff (hc : CloneStrengths d d') [Nonempty X] {s : S} {u v : O ⊕ X}
    (huv : proj u ≠ proj v) : Reach d' s u v ↔ Reach d s (proj u) (proj v) := by
  refine ⟨fun h => reach_proj hc h huv, fun h => ?_⟩
  -- choose the clone of u or of v, if there is one
  obtain ⟨k, hu, hv⟩ : ∃ k : X, lift k (proj u) = u ∧ lift k (proj v) = v := by
    rcases u with u | k <;> rcases v with v | l
    · exact ⟨Classical.arbitrary X, rfl, rfl⟩
    · exact ⟨l, rfl, rfl⟩
    · exact ⟨k, rfl, rfl⟩
    · exact absurd rfl huv
  have := reach_lift hc k h
  rwa [hu, hv] at this

theorem beats_clone_iff (hc : CloneStrengths d d') [Nonempty X] {u v : O ⊕ X}
    (huv : proj u ≠ proj v) : Beats d' u v ↔ Beats d (proj u) (proj v) := by
  unfold Beats
  simp only [reach_clone_iff hc huv, reach_clone_iff hc (Ne.symm huv)]

/-- **Proposition 20, condition 1′, outsiders.** An outsider is a winner
    after cloning exactly when it was a winner before. -/
theorem prop20_outsider (hc : CloneStrengths d d') [Nonempty X] (u : O) :
    Winner d' (.inl u : O ⊕ X) ↔ Winner d (some u) := by
  constructor
  · intro h a hb
    by_cases ha : a = some u
    · subst ha; exact beats_irrefl d _ hb
    · refine h (lift (Classical.arbitrary X) a) ?_
      have hne : proj (lift (Classical.arbitrary X) a) ≠ proj (.inl u : O ⊕ X) := by
        rw [proj_lift]; exact ha
      rw [beats_clone_iff hc hne, proj_lift]
      exact hb
  · intro h w hb
    by_cases hw : proj w = some u
    · rcases w with w | k
      · simp only [proj, Option.some.injEq] at hw; subst hw; exact beats_irrefl d' _ hb
      · simp [proj] at hw
    · exact h (proj w) ((beats_clone_iff hc hw).1 hb)

/-- **Proposition 20, condition 1′, clones.** A clone is a winner after
    cloning exactly when x was a winner and no clone beats it. -/
theorem prop20_member (hc : CloneStrengths d d') [Nonempty X] (k : X) :
    Winner d' (.inr k : O ⊕ X) ↔ Winner d none ∧ ∀ l : X, ¬ Beats d' (.inr l) (.inr k) := by
  constructor
  · intro h
    refine ⟨fun a hb => ?_, fun l => h _⟩
    rcases a with _ | u
    · exact beats_irrefl d _ hb
    · exact h (.inl u) ((beats_clone_iff hc (by simp [proj])).2 hb)
  · rintro ⟨h, hX⟩ w hb
    rcases w with u | l
    · exact h (some u) ((beats_clone_iff hc (by simp [proj])).1 hb)
    · exact hX l hb

/-- Some clone is a winner exactly when x was a winner. -/
theorem prop20_some_member (hc : CloneStrengths d d') [Fintype X] [Nonempty X] :
    (∃ k : X, Winner d' (.inr k : O ⊕ X)) ↔ Winner d none := by
  constructor
  · rintro ⟨k, hk⟩
    exact ((prop20_member hc k).1 hk).1
  · intro h
    classical
    obtain ⟨_, hk, hmax⟩ := exists_unbeaten d' (Finset.univ.map Function.Embedding.inr)
      (Finset.univ_nonempty.map)
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hk
    refine ⟨k, (prop20_member hc k).2 ⟨h, fun l => hmax _ ?_⟩⟩
    exact Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩

end Clones

/-! ### Condition 2′: one ballot makes a winner the single winner -/

section OneBallot

variable {α : Type*}

/-- The margins of a strict ranking given by an injective map f into a
    linear order, smaller is better. -/
def ballot {β : Type*} [LinearOrder β] (f : α → β) (u v : α) : ℤ :=
  if f u < f v then 1 else if f v < f u then -1 else 0

/-- Paths of a given number of steps. -/
inductive PathN (R : α → α → Prop) : α → α → ℕ → Prop
  | one {u v} : R u v → PathN R u v 1
  | tail {u v w n} : PathN R u v n → R v w → PathN R u w (n + 1)

lemma pathN_iff {R : α → α → Prop} {u v : α} : TransGen R u v ↔ ∃ n, PathN R u v n := by
  constructor
  · intro h
    induction h with
    | single h => exact ⟨1, .one h⟩
    | tail _ h ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .tail hn h⟩
  · rintro ⟨n, h⟩
    induction h with
    | one h => exact TransGen.single h
    | tail _ h ih => exact TransGen.tail ih h

lemma pathN_pos {R : α → α → Prop} {u v : α} {n : ℕ} (h : PathN R u v n) : 1 ≤ n := by
  cases h <;> omega

variable (G : α → α → ℤ)

/-- Reaching at a level implies some step has at least that strength. -/
lemma reach_le_sup {s : ℤ} {u v : α} (h : Reach G s u v) :
    ∃ a b, s ≤ G a b := by
  induction h with
  | single h => exact ⟨_, _, h.2⟩
  | tail _ h _ => exact ⟨_, _, h.2⟩

variable [Fintype α]

/-- Between different candidates there is a largest level of reaching. -/
lemma exists_top (u v : α) (huv : u ≠ v) :
    ∃ t, Reach G t u v ∧ ¬ Reach G (t + 1) u v := by
  classical
  have : Nonempty (α × α) := ⟨(u, u)⟩
  set M := Finset.univ.sup' Finset.univ_nonempty (fun p : α × α => G p.1 p.2)
  have hM : ∀ s, Reach G s u v → s ≤ M := by
    intro s h
    obtain ⟨a, b, hab⟩ := reach_le_sup G h
    exact hab.trans (Finset.le_sup' (fun p : α × α => G p.1 p.2) (Finset.mem_univ (a, b)))
  have h0 : Reach G (G u v) u v := TransGen.single ⟨huv, le_rfl⟩
  -- the largest level among G u v, …, M
  have hbdd : BddAbove {s | Reach G s u v} := ⟨M, fun s hs => hM s hs⟩
  obtain ⟨t, ht, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, fun s hs => hM s hs⟩ ⟨_, h0⟩
  exact ⟨t, ht, fun h => by have := hmax _ h; omega⟩

/-- The largest level at which u reaches v (0 when u = v). -/
noncomputable def top (u v : α) : ℤ := by
  classical
  exact if h : u ≠ v then Classical.choose (exists_top G u v h) else 0

lemma reach_top {u v : α} (h : u ≠ v) : Reach G (top G u v) u v := by
  unfold top; simp only [ne_eq, h, not_false_eq_true, ↓reduceDIte]; exact (Classical.choose_spec (exists_top G u v h)).1

lemma reach_iff_le {u v : α} (h : u ≠ v) (s : ℤ) : Reach G s u v ↔ s ≤ top G u v := by
  constructor
  · intro hs
    by_contra hlt
    push Not at hlt
    have : ¬ Reach G (top G u v + 1) u v := by
      unfold top; simp only [ne_eq, h, not_false_eq_true, ↓reduceDIte]; exact (Classical.choose_spec (exists_top G u v h)).2
    exact this (reach_mono (by omega) hs)
  · intro hs; exact reach_mono hs (reach_top G h)

variable (a : α)

/-- The least number of steps of a path from a to v at its largest
    level. -/
noncomputable def dist (v : α) : ℕ := by
  classical
  exact if h : ∃ n, PathN (Step G (top G a v)) a v n then Nat.find h else 0

/-- The rank in a strict order given by an injective map: the number of
    candidates before. -/
noncomputable def rank {β : Type*} [LinearOrder β] (f : α → β) (v : α) : ℕ :=
  (Finset.univ.filter (fun u => f u < f v)).card

lemma rank_lt_iff {β : Type*} [LinearOrder β] {f : α → β} (hf : Function.Injective f)
    (u v : α) : rank f u < rank f v ↔ f u < f v := by
  have key : ∀ u v, f u < f v → rank f u < rank f v := by
    intro u v h
    apply Finset.card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans h
    · have := hsub (show u ∈ Finset.univ.filter (fun w => f w < f v) by simp [h])
      simp at this
  constructor
  · intro h
    rcases lt_trichotomy (f u) (f v) with h' | h' | h'
    · exact h'
    · exact absurd (hf h' ▸ h) (lt_irrefl _)
    · exact absurd (key _ _ h') (by omega)
  · exact key u v

lemma ballot_rank {β : Type*} [LinearOrder β] {f : α → β} (hf : Function.Injective f) :
    ballot (rank f) = ballot f := by
  funext u v
  simp only [ballot, rank_lt_iff hf]

variable [DecidableEq α]

/-- The key of the ranking: a first; then the strength of the strongest
    path to a, largest first; then that of the strongest path from a,
    largest first; then the number of steps. -/
noncomputable def key (v : α) : Lex (ℕ × Lex (ℤ × Lex (ℤ × ℕ))) :=
  toLex (if v = a then 0 else 1, toLex (-top G v a, toLex (-top G a v, dist G a v)))

variable {G a}

/-- For a winner a, every other candidate v has a predecessor e on a
    strongest path from a: the step from e to v is at least as strong as
    the strongest path from a to v, e has smaller key, and e is a or is
    reached from a at that level. -/
lemma exists_pred (ha : Winner G a) {v : α} (hv : v ≠ a) :
    ∃ e, e ≠ v ∧ top G a v ≤ G e v ∧ key G a e < key G a v ∧
      (e = a ∨ Reach G (top G a v) a e) := by
  classical
  have hav : a ≠ v := Ne.symm hv
  set s := top G a v
  have hex : ∃ n, PathN (Step G s) a v n := pathN_iff.1 (reach_top G hav)
  have hdist : dist G a v = Nat.find hex := by simp [dist, s, hex]
  have hspec := Nat.find_spec hex
  -- the last step of a shortest path
  obtain ⟨e, hstep, hpre⟩ : ∃ e, Step G s e v ∧
      (e = a ∧ Nat.find hex = 1 ∨ PathN (Step G s) a e (Nat.find hex - 1)) := by
    generalize hk : Nat.find hex = k at hspec
    cases hspec with
    | one h => exact ⟨a, h, Or.inl ⟨rfl, rfl⟩⟩
    | @tail e _ n hp h => exact ⟨e, h, Or.inr (by simpa using hp)⟩
  refine ⟨e, hstep.1, hstep.2, ?_, ?_⟩
  swap
  · rcases hpre with ⟨rfl, -⟩ | hp
    · exact Or.inl rfl
    · exact Or.inr (pathN_iff.2 ⟨_, hp⟩)
  by_cases hea : e = a
  · subst hea
    simp [key, hv, Prod.Lex.toLex_lt_toLex]
  -- the strongest path back to a: no shorter from v than from e
  have hpre' : PathN (Step G s) a e (Nat.find hex - 1) := by
    rcases hpre with ⟨h, -⟩ | hp
    · exact absurd h hea
    · exact hp
  have hve : top G v a ≤ top G e a := by
    rw [← reach_iff_le G hea]
    have hva := reach_top G hv
    -- a winner: the strongest path back is no stronger than the one out
    have hle : top G v a ≤ s := by
      by_contra hlt
      push Not at hlt
      have hb : Beats G v a := ⟨top G v a, hva, fun h => by
        have := (reach_iff_le G hav _).1 h; omega⟩
      exact ha v hb
    exact TransGen.head ⟨hstep.1, hle.trans hstep.2⟩ hva
  have hae : s ≤ top G a e := (reach_iff_le G (Ne.symm hea) _).1 ?_
  swap
  · exact pathN_iff.2 ⟨_, hpre'⟩
  have hdist_e : top G a e = s → dist G a e ≤ Nat.find hex - 1 := by
    intro heq
    have hp2 : PathN (Step G (top G a e)) a e (Nat.find hex - 1) := by rw [heq]; exact hpre'
    have hex' : ∃ n, PathN (Step G (top G a e)) a e n := ⟨_, hp2⟩
    simp only [dist, hex', ↓reduceDIte]
    exact Nat.find_min' hex' hp2
  have hpos : 1 ≤ Nat.find hex := pathN_pos hspec
  have hpos' : 1 ≤ Nat.find hex - 1 := pathN_pos hpre'
  simp only [key, hea, hv, ↓reduceIte]
  rw [Prod.Lex.toLex_lt_toLex]
  right
  refine ⟨rfl, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_or_eq_of_le hve with hlt | heq
  · left; omega
  right
  refine ⟨by omega, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_or_eq_of_le hae with hlt | heq'
  · left; omega
  right
  refine ⟨by omega, ?_⟩
  have := hdist_e heq'.symm
  omega

/-- **Proposition 20, condition 2′** (after Schulze 2011). If a is a
    winner, one more ballot, a strict ranking with a first, makes a beat
    every other candidate. -/
theorem prop20_one_ballot (ha : Winner G a) :
    ∃ f : α → ℕ, Function.Injective f ∧ (∀ v, v ≠ a → f a < f v) ∧
      ∀ g, g ≠ a → Beats (G + ballot f) a g := by
  classical
  -- the ranking: the key, made injective by an enumeration
  let e := Fintype.equivFin α
  let k : α → Lex (Lex (ℕ × Lex (ℤ × Lex (ℤ × ℕ))) × ℕ) := fun v => toLex (key G a v, (e v : ℕ))
  have hk : Function.Injective k := by
    intro u v h
    simp only [k, toLex_inj, Prod.mk.injEq] at h
    exact e.injective (Fin.ext h.2)
  have hkey : ∀ u v, key G a u < key G a v → k u < k v := by
    intro u v h
    simp only [k, Prod.Lex.toLex_lt_toLex]
    exact Or.inl h
  have hka : ∀ v, v ≠ a → k a < k v := by
    intro v hv
    apply hkey
    simp [key, hv, Prod.Lex.toLex_lt_toLex]
  refine ⟨rank k, fun u v h => hk ?_, fun v hv => (rank_lt_iff hk a v).2 (hka v hv), ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd h ((rank_lt_iff hk u v).2 h').ne
    · exact absurd h ((rank_lt_iff hk v u).2 h').ne'
  rw [ballot_rank hk]
  set G' := G + ballot k
  -- (A) the strongest paths from a gain one
  have hA : ∀ v, v ≠ a → Reach G' (top G a v + 1) a v := by
    intro v
    induction v using (InvImage.wf (rank k) wellFounded_lt).induction with
    | _ v ih => ?_
    intro hv
    obtain ⟨e', hev, hle, hlt, hpre⟩ := exists_pred ha hv
    have hstep : Step G' (top G a v + 1) e' v := by
      refine ⟨hev, ?_⟩
      simp only [G', Pi.add_apply, ballot, hkey _ _ hlt, ↓reduceIte]
      omega
    by_cases hea : e' = a
    · rw [hea] at hstep; exact TransGen.single hstep
    · have hre := hpre.resolve_left hea
      have hle' : top G a v ≤ top G a e' := (reach_iff_le G (Ne.symm hea) _).1 hre
      exact TransGen.tail
        (reach_mono (by omega) (ih e' ((rank_lt_iff hk _ _).2 (hkey _ _ hlt)) hea)) hstep
  intro g hg
  set s := top G a g
  refine ⟨s + 1, hA g hg, fun hga => ?_⟩
  -- (B) no path back at that level: it would have to enter T from outside
  let T : α → Prop := fun h => h = a ∨ Reach G (s + 1) h a
  have hgT : ¬ T g := by
    rintro (h | h)
    · exact hg h
    · have : top G g a ≤ top G a g := by
        by_contra hlt
        push Not at hlt
        exact ha g ⟨top G g a, reach_top G hg, fun h' => by
          have := (reach_iff_le G (Ne.symm hg) _).1 h'; omega⟩
      have := (reach_iff_le G hg _).1 h
      omega
  have hcross : ∀ u v, ¬ T u → T v → ¬ Step G' (s + 1) u v := by
    intro u v hu hv hst
    have hua : u ≠ a := fun h => hu (Or.inl h)
    have hnu : ¬ Reach G (s + 1) u a := fun h => hu (Or.inr h)
    -- r ranks v above u
    have hvu : k v < k u := by
      apply hkey
      rcases hv with rfl | hv
      · simp [key, hua, Prod.Lex.toLex_lt_toLex]
      · by_cases hva : v = a
        · subst hva; simp [key, hua, Prod.Lex.toLex_lt_toLex]
        have h1 := (reach_iff_le G hva _).1 hv
        have h2 : ¬ s + 1 ≤ top G u a := fun h => hnu ((reach_iff_le G hua _).2 h)
        simp only [key, hua, hva, ↓reduceIte, Prod.Lex.toLex_lt_toLex]
        simp only [lt_self_iff_false, true_and, false_or]
        left; omega
    have hG : s + 1 ≤ G u v := by
      have := hst.2
      have hnot : ¬ k u < k v := lt_asymm hvu
      simp only [G', Pi.add_apply, ballot, hnot, hvu, ↓reduceIte] at this
      omega
    apply hu
    rcases hv with rfl | hv
    · exact Or.inr (TransGen.single ⟨hst.1, hG⟩)
    · exact Or.inr (TransGen.head ⟨hst.1, hG⟩ hv)
  -- every path from outside T into T crosses
  have : ∀ u v, Reach G' (s + 1) u v → ¬ T u → ¬ T v := by
    intro u v h hu
    induction h with
    | single hst => exact fun hv => hcross _ _ hu hv hst
    | tail _ hst ih => exact fun hv => hcross _ _ ih hv hst
  exact this g a hga hgT (Or.inl rfl)

omit [Fintype α] [DecidableEq α] in
/-- A candidate that beats every other is the only winner. -/
lemma winner_iff_of_beats {d : α → α → ℤ} {a : α} (h : ∀ g, g ≠ a → Beats d a g) (v : α) :
    Winner d v ↔ v = a := by
  constructor
  · intro hv
    by_contra hva
    exact hv a (h v hva)
  · rintro rfl w hw
    by_cases hwa : w = v
    · subst hwa; exact beats_irrefl d w hw
    · exact beats_irrefl d _ (beats_trans (h w hwa) hw)

/-- With the ballot of `prop20_one_ballot` added, a is the single
    winner. -/
theorem prop20_single_winner (ha : Winner G a) :
    ∃ f : α → ℕ, Function.Injective f ∧ (∀ v, v ≠ a → f a < f v) ∧
      ∀ v, Winner (G + ballot f) v ↔ v = a := by
  obtain ⟨f, hf, hfa, hb⟩ := prop20_one_ballot ha
  exact ⟨f, hf, hfa, winner_iff_of_beats hb⟩

end OneBallot

end Schulze
