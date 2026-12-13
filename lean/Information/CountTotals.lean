/-
  Counts of totals in the frame of *Strategic Information*: the statement of
  Proposition 3 of *Bounds from Criteria*
  (`notes/strategy/strategic-information/bounds.md`, Section 3) that a method that
  counts totals has rank at most m − 1, and with it, without a hypothesis on
  the rank, the rest of Proposition 3, Corollary 5, and Proposition 4 of
  *Intensities and the Utilitarian Target*.

  Setting. At a fixed poll a voter of type t adds `c x t` to the total of
  candidate x. The note counts the totals up to a number added to all of
  them. Here this is the matrix `totals c b` of the differences to the total
  of a candidate b, with one row for each of the other candidates.

  * `cnt_totals_iff`: two histograms have the same count `totals c b` exactly
    when their totals differ by one number added to all. So the count is the
    one of the note, and it does not depend on b.
  * `rank_totals`: its rank is at most m − 1. `rank_totals_size`: with the
    size of the electorate at most m.
  * `prop3_totals`: if a count of totals certifies its leader, its row space
    with the size is spanned by the leader's margins and the size.
  * `cor5_totals`: such a count keeps opposite voters equal.
  * `prop4_totals`: such a count gives the same column to two types that
    prefer the same candidates to the leader.

  The last three are `LeaderRank.prop3_rowspace`, `LeaderRank.cor5` and
  `Intensity.prop4` with the hypothesis on the rank discharged. The candidate
  b need not be the leader.
-/

module

public import Mathlib
public import Information.LeaderRank
public import Information.Intensity

@[expose] public section

open Finset Matrix StrategicCount Certification LeaderRank

namespace CountTotals

variable {m : ℕ} {T : Type*} [Fintype T]

/-- The totals up to a number added to all: differences to the total of b. -/
def totals (c : Fin m → T → ℤ) (b : Fin m) : Matrix {x // x ≠ b} T ℤ :=
  fun x t => c x t - c b t

lemma cnt_totals (c : Fin m → T → ℤ) (b : Fin m) (h : T → ℕ) (x : {x // x ≠ b}) :
    cnt (totals c b) h x = cnt (Matrix.of c) h x - cnt (Matrix.of c) h b := by
  simp [cnt, totals, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- **The convention.** Two histograms have the same count exactly when their
    totals differ by one number added to all. -/
theorem cnt_totals_iff (c : Fin m → T → ℤ) (b : Fin m) (h h' : T → ℕ) :
    cnt (totals c b) h = cnt (totals c b) h' ↔
      ∃ k : ℤ, ∀ x, cnt (Matrix.of c) h x = cnt (Matrix.of c) h' x + k := by
  constructor
  · intro e
    refine ⟨cnt (Matrix.of c) h b - cnt (Matrix.of c) h' b, fun x => ?_⟩
    by_cases hx : x = b
    · subst hx; ring
    · have := congr_fun e ⟨x, hx⟩
      rw [cnt_totals, cnt_totals] at this
      simp only at this
      linarith
  · rintro ⟨k, hk⟩
    funext x
    rw [cnt_totals, cnt_totals, hk, hk]
    ring

/-- **A count of totals has rank at most m − 1.** -/
theorem rank_totals (c : Fin m → T → ℤ) (b : Fin m) : (qM (totals c b)).rank ≤ m - 1 := by
  have h := Matrix.rank_le_card_height (qM (totals c b))
  have hc := card_leader b
  rw [Fintype.card_option] at hc
  omega

/-- With the size of the electorate, rank at most m. -/
theorem rank_totals_size (c : Fin m → T → ℤ) (b : Fin m) :
    (qM (withSize (totals c b))).rank ≤ m := by
  have h1 := rank_withSize_le (totals c b)
  have h2 := rank_totals c b
  have := b.pos
  omega

variable [DecidableEq T] (ρ : T → Equiv.Perm (Fin m))

/-- **Proposition 3 for counts of totals.** -/
theorem prop3_totals (hρ : Function.Surjective ρ) (c : Fin m → T → ℤ) (a b : Fin m)
    (hC : Certifies (totals c b) (fun (e : {x // x ≠ a}) t => sgn (ρ t) a e)) :
    Submodule.span ℚ (Set.range (qM (withSize (totals c b))).row) =
      Submodule.span ℚ (Set.range (leaderRow ρ a)) :=
  prop3_rowspace ρ hρ _ a hC (rank_totals_size c b)

/-- **Corollary 5 for counts of totals.** -/
theorem cor5_totals (hρ : Function.Surjective ρ) (c : Fin m → T → ℤ) (a b : Fin m)
    (hC : Certifies (totals c b) (fun (e : {x // x ≠ a}) t => sgn (ρ t) a e))
    (opp : T → T) (hopp : ∀ t y, ρ (opp t) y = Fin.rev (ρ t y)) :
    Submodule.span ℚ (Set.range (qM (withSize (totals c b))).row) ≤
      OppositeVoters.odd opp ⊤ :=
  cor5 ρ hρ _ a hC (rank_totals_size c b) opp hopp

/-- **Proposition 4 of the note on intensities, for counts of totals.** -/
theorem prop4_totals (hρ : Function.Surjective ρ) (c : Fin m → T → ℤ) (a b : Fin m)
    (hC : Certifies (totals c b) (fun (e : {x // x ≠ a}) t => sgn (ρ t) a e)) {t t' : T}
    (hS : ∀ x, x ≠ a → (ρ t a < ρ t x ↔ ρ t' a < ρ t' x)) (x : {x // x ≠ b}) :
    totals c b x t = totals c b x t' :=
  Intensity.prop4 ρ hρ _ a hC (rank_totals_size c b) hS x

end CountTotals
