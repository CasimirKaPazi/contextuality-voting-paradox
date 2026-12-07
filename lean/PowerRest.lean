module

public import Mathlib

@[expose] public section

/-!
# Power and rest: where the usual methods stand

*Power and Rest* (`notes/alignment/power-and-rest.md`), Proposition 1. A game form gives each
voter `i` a set of ballots `B i`, not empty, and an outcome `g b` for every profile of ballots.
A coalition S *forces* a set of candidates A if it has ballots with which the outcome lies in A
whatever the others cast (`Forces`). The assumption of the proposition (`MajorityDecides`): every
set of more than half of the voters can force any single candidate. With strict rankings `r i`
(smaller is better), a candidate x is *blocked* if some coalition, not empty, can force a set all
of whose members every member of the coalition prefers to x (`Blocked`), and the core is the set
of candidates not blocked.

* `minority_excludes_nothing`: a set of fewer than half of the voters forces only the set of all
  candidates. `majority_excludes_all_but_one` is the assumption itself. So the veto function is
  the majority function.
* `core_iff_condorcet`: with an odd number of voters, a candidate is in the core exactly when it
  is the sincere Condorcet winner. So the core is the Condorcet winner where there is one and is
  empty otherwise.

* `majorityDecides_of`: the assumption holds for every method in which a ballot for x alone,
  cast by more than half, elects x: plurality, approval, and every method that elects a reported
  Condorcet winner, with x ranked first. The methods themselves are not defined here.
-/

open Finset

namespace PowerRest

variable {V X : Type*} [Fintype V] [DecidableEq V] {B : V → Type*}

/-- The profile that takes the ballots of `s` on `S` and those of `t` elsewhere. -/
def mix (S : Finset V) (s t : ∀ i, B i) : ∀ i, B i := fun i => if i ∈ S then s i else t i

/-- S forces A: it has ballots with which the outcome lies in A whatever the others cast. -/
def Forces (g : (∀ i, B i) → X) (S : Finset V) (A : Set X) : Prop :=
  ∃ s : ∀ i, B i, ∀ t : ∀ i, B i, g (mix S s t) ∈ A

/-- Every set of more than half of the voters can elect any candidate. -/
def MajorityDecides (g : (∀ i, B i) → X) : Prop :=
  ∀ S : Finset V, Fintype.card V < 2 * S.card → ∀ x, Forces g S {x}

/-- **Proposition 1, the veto function below half.** If every majority can elect any candidate,
a set of fewer than half of the voters can force no set that excludes a candidate. -/
theorem minority_excludes_nothing {g : (∀ i, B i) → X} (hg : MajorityDecides g) (S : Finset V)
    (hS : 2 * S.card < Fintype.card V) (A : Set X) (hA : Forces g S A) : A = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨s, hs⟩ := hA
  have hc : Fintype.card V < 2 * (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]; omega
  obtain ⟨s', hs'⟩ := hg (univ \ S) hc x
  have h1 := hs s'
  have h2 := hs' s
  have e : mix (univ \ S) s' s = mix S s s' := by
    funext i; by_cases hi : i ∈ S <;> simp [mix, hi]
  rw [e] at h2
  rw [Set.mem_singleton_iff.1 h2] at h1
  exact h1

/-- **Proposition 1, the veto function above half**: the assumption, read as a veto, says that a
majority can exclude all candidates but any one. -/
theorem majority_excludes_all_but_one {g : (∀ i, B i) → X} (hg : MajorityDecides g)
    (S : Finset V) (hS : Fintype.card V < 2 * S.card) (x : X) : Forces g S {x} := hg S hS x

/-- x is blocked: some coalition, not empty, forces a set all of whose members each of its members
prefers to x. -/
def Blocked (g : (∀ i, B i) → X) (r : V → X → ℕ) (x : X) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ ∃ A : Set X, Forces g S A ∧ ∀ i ∈ S, ∀ y ∈ A, r i y < r i x

/-- x beats y: more than half of the voters prefer x to y. -/
def Beats (r : V → X → ℕ) (x y : X) : Prop :=
  Fintype.card V < 2 * (univ.filter fun i => r i x < r i y).card

/-- **Proposition 1, the core.** With an odd number of voters, strict rankings and every majority
able to elect any candidate, a candidate is in the core exactly when it beats every other. -/
theorem core_iff_condorcet [∀ i, Nonempty (B i)] {g : (∀ i, B i) → X} (hg : MajorityDecides g)
    (hodd : Odd (Fintype.card V)) {r : V → X → ℕ} (hr : ∀ i, Function.Injective (r i)) (x : X) :
    ¬ Blocked g r x ↔ ∀ y, y ≠ x → Beats r x y := by
  classical
  -- the counts of the two orders add up to n
  have hsum : ∀ y, y ≠ x → (univ.filter fun i => r i x < r i y).card
      + (univ.filter fun i => r i y < r i x).card = Fintype.card V := fun y hy => by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun i => r i x < r i y)
    rw [card_univ] at this
    rw [← this]
    congr 1
    refine congrArg card (filter_congr fun i _ => ?_)
    have : r i x ≠ r i y := fun e => hy (hr i e).symm
    omega
  obtain ⟨m, hm⟩ := hodd
  constructor
  · intro hcore y hy
    by_contra hb
    unfold Beats at hb
    have h := hsum y hy
    -- the voters who prefer y to x are a majority, and they block x with y
    refine hcore ⟨univ.filter fun i => r i y < r i x, ?_, {y}, hg _ (by omega) y, ?_⟩
    · exact card_pos.1 (by omega)
    · intro i hi z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact (mem_filter.1 hi).2
  · rintro hcw ⟨S, hSne, A, hA, hpref⟩
    by_cases hS : 2 * S.card < Fintype.card V
    · have := minority_excludes_nothing hg S hS A hA
      obtain ⟨i, hi⟩ := hSne
      exact lt_irrefl _ (hpref i hi x (this ▸ Set.mem_univ x))
    · -- a majority forces a set, so its members all prefer some y to x
      have hS' : Fintype.card V < 2 * S.card := by omega
      obtain ⟨s, hs⟩ := hA
      let b : ∀ i, B i := fun i => Classical.arbitrary _
      set y := g (mix S s b)
      have hy := hs b
      have hyx : y ≠ x := by
        intro e
        obtain ⟨i, hi⟩ := hSne
        have := hpref i hi y hy
        rw [e] at this; exact lt_irrefl _ this
      have hsub : S ⊆ univ.filter fun i => r i y < r i x := fun i hi =>
        mem_filter.2 ⟨mem_univ i, hpref i hi y hy⟩
      have h1 := card_le_card hsub
      have h2 := hcw y hyx
      unfold Beats at h2
      have h3 := hsum y hyx
      omega

/-- **The methods of the note.** If each voter has a ballot `c i x` for x alone (the vote for x
under plurality, the approval of x alone, a ranking with x first), and x is elected whenever
more than half cast it, then every majority can elect any candidate. -/
theorem majorityDecides_of [∀ i, DecidableEq (B i)] (g : (∀ i, B i) → X) (c : ∀ i, X → B i)
    (h : ∀ (b : ∀ i, B i) (x : X), Fintype.card V < 2 * (univ.filter fun i => b i = c i x).card →
      g b = x) : MajorityDecides g := by
  intro S hS x
  refine ⟨fun i => c i x, fun t => h _ x ?_⟩
  refine lt_of_lt_of_le hS (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_))
  simp [mix, hi]

end PowerRest
