/-
  *The Equality Criterion and Reversal* (`notes/symmetry/equality-criterion.md`), Section 2: which rules
  ignore a ballot together with its reverse.

  A ballot on m candidates is a permutation giving each candidate its place, 0 the first. A profile
  counts how often each ballot is cast, and `addPair N b` adds b and its reverse.

  * `margin_pair`, `margins_pass`: the pair changes no margin, so every rule of the margins passes.
  * `positional`: a positional rule with weights w, in any order, has the same winners with and without
    every such pair, at every profile, exactly when w_k + w_(m+1−k) is the same for every k.
  * `ballot_before`, `ballot_after`: the random ballot fails. With n voters who all cast b the first
    candidate of b has probability 1, and after adding b and its reverse (n + 1)/(n + 2).
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace OppositeBallots

variable {m : ℕ}

/-- The reverse of a ballot. -/
def rev (b : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) := b.trans Fin.revPerm

@[simp] lemma rev_apply (b : Equiv.Perm (Fin m)) (c : Fin m) : rev b c = Fin.rev (b c) := rfl

/-- The profile N with b and its reverse added. -/
def addPair (N : Equiv.Perm (Fin m) → ℕ) (b : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) → ℕ :=
  fun b' => N b' + (if b' = b then 1 else 0) + (if b' = rev b then 1 else 0)

/-- What the pair adds to a sum over the voters. -/
lemma sum_addPair (N : Equiv.Perm (Fin m) → ℕ) (b : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin m) → ℝ) :
    ∑ b', (addPair N b b' : ℝ) * f b' = ∑ b', (N b' : ℝ) * f b' + f b + f (rev b) := by
  simp only [addPair, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
    sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-! ### Margins -/

/-- The margin of x over y. -/
def margin (N : Equiv.Perm (Fin m) → ℕ) (x y : Fin m) : ℝ :=
  ∑ b, (N b : ℝ) * ((if b x < b y then 1 else 0) - if b y < b x then 1 else 0)

/-- A ballot and its reverse add nothing to any margin. -/
theorem margin_pair (N : Equiv.Perm (Fin m) → ℕ) (b : Equiv.Perm (Fin m)) :
    margin (addPair N b) = margin N := by
  funext x y
  unfold margin
  rw [sum_addPair]
  simp only [rev_apply, Fin.rev_lt_rev]
  ring

/-- Every rule that depends only on the margins ignores the pair. -/
theorem margins_pass {O : Type*} (F : (Fin m → Fin m → ℝ) → O) (N : Equiv.Perm (Fin m) → ℕ)
    (b : Equiv.Perm (Fin m)) : F (margin (addPair N b)) = F (margin N) := by rw [margin_pair]

/-! ### Positional rules -/

/-- The score of a candidate under the weights w. -/
def score (w : Fin m → ℝ) (N : Equiv.Perm (Fin m) → ℕ) (c : Fin m) : ℝ :=
  ∑ b, (N b : ℝ) * w (b c)

/-- The candidates with the highest score. -/
def winners (w : Fin m → ℝ) (N : Equiv.Perm (Fin m) → ℕ) : Set (Fin m) :=
  {c | ∀ d, score w N d ≤ score w N c}

lemma score_pair (w : Fin m → ℝ) (N : Equiv.Perm (Fin m) → ℕ) (b : Equiv.Perm (Fin m)) (c : Fin m) :
    score w (addPair N b) c = score w N c + (w (b c) + w (Fin.rev (b c))) := by
  unfold score
  rw [sum_addPair]
  simp only [rev_apply]
  ring

/-- Where every ballot is cast once all candidates have the same score. -/
lemma score_all (w : Fin m → ℝ) (c d : Fin m) : score w (fun _ => 1) c = score w (fun _ => 1) d := by
  unfold score
  simp only [Nat.cast_one, one_mul]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap c d)) _ _ fun b => ?_
  simp

/-- **Positional rules**: the winners never change with a ballot and its reverse exactly when the
weights of opposite places add up to the same number. -/
theorem positional (w : Fin m → ℝ) :
    (∀ N b, winners w (addPair N b) = winners w N) ↔
      ∀ k l, w k + w (Fin.rev k) = w l + w (Fin.rev l) := by
  constructor
  · intro h k l
    have hall : ∀ c, c ∈ winners w (addPair (fun _ => 1) 1) := fun c => by
      rw [h]; exact fun d => (score_all w d c).le
    have e : ∀ c, score w (addPair (fun _ => 1) 1) c =
        score w (fun _ => 1) c + (w c + w (Fin.rev c)) := fun c => by
      rw [score_pair]; rfl
    have h1 := hall k l
    have h2 := hall l k
    rw [e, e] at h1 h2
    linarith [score_all w k l]
  · intro h N b
    ext c
    refine forall_congr' fun d => ?_
    rw [score_pair, score_pair, h (b d) (b c)]
    exact add_le_add_iff_right _

/-! ### The random ballot -/

/-- The probability of c under the random ballot: the share of the voters who put c first. -/
noncomputable def randomBallot (N : Equiv.Perm (Fin (m + 2)) → ℕ) (c : Fin (m + 2)) : ℝ :=
  (∑ b, (N b : ℝ) * if b c = 0 then 1 else 0) / ∑ b, (N b : ℝ) * 1

/-- The profile in which n voters all cast b. -/
def same (n : ℕ) (b : Equiv.Perm (Fin (m + 2))) : Equiv.Perm (Fin (m + 2)) → ℕ :=
  fun b' => if b' = b then n else 0

lemma sum_same (n : ℕ) (b : Equiv.Perm (Fin (m + 2))) (f : Equiv.Perm (Fin (m + 2)) → ℝ) :
    ∑ b', (same n b b' : ℝ) * f b' = n * f b := by
  simp only [same, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- The candidate that all voters put first has probability 1. -/
theorem ballot_before {n : ℕ} (hn : 0 < n) (b : Equiv.Perm (Fin (m + 2))) :
    randomBallot (same n b) (b.symm 0) = 1 := by
  unfold randomBallot
  rw [sum_same, sum_same]
  simp [hn.ne']

/-- After adding the ballot and its reverse the probability is (n + 1)/(n + 2). -/
theorem ballot_after (n : ℕ) (b : Equiv.Perm (Fin (m + 2))) :
    randomBallot (addPair (same n b) b) (b.symm 0) = (n + 1) / (n + 2) := by
  have h : ¬ Fin.rev (0 : Fin (m + 2)) = 0 := by
    rw [Fin.rev_zero]; exact Fin.last_pos.ne'
  unfold randomBallot
  rw [sum_addPair, sum_addPair, sum_same, sum_same]
  simp only [rev_apply, Equiv.apply_symm_apply, ite_true, ite_eq_right h]
  congr 1 <;> ring

end OppositeBallots
