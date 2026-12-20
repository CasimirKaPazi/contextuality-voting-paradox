/-
  Four alternatives: the rules of `FourAlternativesRules.lean` written on the six counts of a profile, the checks that the
  kernel runs over all tuples of counts, and the smaller ones of these checks. `va` to `vd` are the shares of the lottery
  rule, `bl` the winner of the deterministic rule. The checks are spread over this file, `FourAlternativesJoins.lean` and
  `FourAlternativesExtensions.lean`, which import one another in a row, so that they need little memory.
-/
module

public import Mathlib
public import Consistency.FourAlternatives

@[expose] public section

namespace FourAlternatives

/-! ### Six counts -/

/-- Six counts ab, ac, ad, bc, bd, cd. -/
abbrev Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def add6 : Six → Six → Six
  | (a, b, c, d, e, f), (a', b', c', d', e', f') => (a + a', b + b', c + c', d + d', e + e', f + f')

/-- The triangle inequalities for three alternatives, with the counts of xy, yz and xz. -/
def tri (s xy yz xz : ℕ) : Bool := xz ≤ xy + yz && xy + yz ≤ xz + s

/-- All six-tuples up to s with the triangle inequalities and the first count ab. -/
def tuplesAt (s ab : ℕ) : List Six :=
  (List.range (s + 1)).flatMap fun ac => (List.range (s + 1)).flatMap fun ad =>
    ((List.range (s + 1)).filter fun bc => tri s ab bc ac).flatMap fun bc =>
      ((List.range (s + 1)).filter fun bd => tri s ab bd ad).flatMap fun bd =>
        ((List.range (s + 1)).filter fun cd => tri s ac cd ad && tri s bc cd bd).map fun cd => (ab, ac, ad, bc, bd, cd)

def tuples (s : ℕ) : List Six := (List.range (s + 1)).flatMap (tuplesAt s)

lemma mem_tuples {s ab ac ad bc bd cd : ℕ} (h1 : ab ≤ s) (h2 : ac ≤ s) (h3 : ad ≤ s) (h4 : bc ≤ s) (h5 : bd ≤ s)
    (h6 : cd ≤ s) (t1 : tri s ab bc ac) (t2 : tri s ab bd ad) (t3 : tri s ac cd ad) (t4 : tri s bc cd bd) :
    (ab, ac, ad, bc, bd, cd) ∈ tuples s := by
  simp only [tuples, tuplesAt, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true]
  exact ⟨ab, by omega, ac, by omega, ad, by omega, bc, ⟨by omega, t1⟩, bd, ⟨by omega, t2⟩, cd, ⟨by omega, t3, t4⟩, rfl⟩

/-! ### The rules on six counts -/

/-- Won less lost, shifted to 0, 1, 2. -/
def won (s a : ℕ) : ℕ := (if s < 2 * a then 1 else 0) + (if s ≤ 2 * a then 1 else 0)

/-- The key of an alternative that is above the three others for a, b and c of the s voters. -/
def key (s a b c : ℕ) : ℕ :=
  16 * min a (min b c) + if s = 4 ∨ s = 5 then max (min a b) (min (max a b) c)
    else if s = 3 ∨ s = 6 then won s a + won s b + won s c else 0

/-- The share of the first key, in 24ths: the largest keys share evenly. -/
def sh (A B C D : ℕ) : ℕ :=
  if B ≤ A ∧ C ≤ A ∧ D ≤ A then
    24 / (1 + (if B = A then 1 else 0) + (if C = A then 1 else 0) + (if D = A then 1 else 0)) else 0

/-- The four keys. -/
def ka (s : ℕ) : Six → ℕ | (ab, ac, ad, _, _, _) => key s ab ac ad
def kb (s : ℕ) : Six → ℕ | (ab, _, _, bc, bd, _) => key s (s - ab) bc bd
def kc (s : ℕ) : Six → ℕ | (_, ac, _, bc, _, cd) => key s (s - ac) (s - bc) cd
def kd (s : ℕ) : Six → ℕ | (_, _, ad, _, bd, cd) => key s (s - ad) (s - bd) (s - cd)

/-- The four shares. -/
def va (s : ℕ) (c : Six) : ℕ := sh (ka s c) (kb s c) (kc s c) (kd s c)
def vb (s : ℕ) (c : Six) : ℕ := sh (kb s c) (ka s c) (kc s c) (kd s c)
def vc (s : ℕ) (c : Six) : ℕ := sh (kc s c) (ka s c) (kb s c) (kd s c)
def vd (s : ℕ) (c : Six) : ℕ := sh (kd s c) (ka s c) (kb s c) (kc s c)

/-- The support of the first alternative. -/
def sa : Six → ℕ | (ab, ac, ad, _, _, _) => min ab (min ac ad)

def sorted : Six → Bool | (ab, ac, ad, _, _, _) => ab ≤ ac && ac ≤ ad

/-- The key of the deterministic rule: the Borda score, then the support; a Condorcet winner is above all. -/
def bk (s a b c : ℕ) : ℕ := if s < 2 * min a (min b c) then 1000 else 16 * (a + b + c) + min a (min b c)

/-- The winner of the deterministic rule. -/
def bl (s : ℕ) : Six → Fin 4
  | (ab, ac, ad, bc, bd, cd) =>
    let A := bk s ab ac ad
    let B := bk s (s - ab) bc bd
    let C := bk s (s - ac) (s - bc) cd
    let D := bk s (s - ad) (s - bd) (s - cd)
    if B ≤ A ∧ C ≤ A ∧ D ≤ A then 0 else if C ≤ B ∧ D ≤ B then 1 else if D ≤ C then 2 else 3

/-! ### The checks -/

/-- The join inequality at the first alternative, for parts of s and t voters: the first gives it more than 1/2 and has
its counts sorted, the smallest being i, and in the second it is no Condorcet winner. -/
def checkJ (s t i : ℕ) : Bool :=
  ((tuples t).filter fun d => 2 * sa d ≤ t && 0 < va t d).all fun d =>
    ((tuplesAt s i).filter fun c => sorted c && 12 < va s c).all fun c => va s c + va t d ≤ 24 + va (s + t) (add6 c d)

/-- The counts of one voter who ranks a, b, c, d in this order. -/
def one : Six := (1, 1, 1, 1, 1, 1)

/-- Participation for the added voter abcd. -/
def checkE (s i : ℕ) : Bool :=
  (tuplesAt s i).all fun c => va s c ≤ va (s + 1) (add6 c one) &&
    (va s c + vb s c ≤ va (s + 1) (add6 c one) + vb (s + 1) (add6 c one) &&
      va s c + vb s c + vc s c ≤ va (s + 1) (add6 c one) + vb (s + 1) (add6 c one) + vc (s + 1) (add6 c one))

/-- Consistency of the deterministic rule, for parts of s and t voters that elect w. -/
def checkB (w : Fin 4) (s t : ℕ) : Bool :=
  ((tuples s).filter fun c => bl s c == w).all fun c =>
    ((tuples t).filter fun d => bl t d == w).all fun d => bl (s + t) (add6 c d) == w

/-- The counts of one voter with the ranking i. -/
def vec (i : Fin 24) : Six :=
  let w := fun x y : Fin 4 => if rk i x < rk i y then 1 else 0
  (w 0 1, w 0 2, w 0 3, w 1 2, w 1 3, w 2 3)

/-- The place of x when the four places are given. -/
def place (r : ℕ × ℕ × ℕ × ℕ) (x : Fin 4) : ℕ :=
  if x = 0 then r.1 else if x = 1 then r.2.1 else if x = 2 then r.2.2.1 else r.2.2.2

/-- The 24 rankings of the added voter, each with its counts and the places of a, b, c and d. -/
def votes : List (Six × ℕ × ℕ × ℕ × ℕ) :=
  [((1, 1, 1, 1, 1, 1), 0, 1, 2, 3), ((1, 1, 1, 1, 1, 0), 0, 1, 3, 2), ((1, 1, 1, 0, 1, 1), 0, 2, 1, 3),
   ((1, 1, 1, 0, 0, 1), 0, 3, 1, 2), ((1, 1, 1, 1, 0, 0), 0, 2, 3, 1), ((1, 1, 1, 0, 0, 0), 0, 3, 2, 1),
   ((0, 1, 1, 1, 1, 1), 1, 0, 2, 3), ((0, 1, 1, 1, 1, 0), 1, 0, 3, 2), ((0, 0, 1, 1, 1, 1), 2, 0, 1, 3),
   ((0, 0, 0, 1, 1, 1), 3, 0, 1, 2), ((0, 1, 0, 1, 1, 0), 2, 0, 3, 1), ((0, 0, 0, 1, 1, 0), 3, 0, 2, 1),
   ((1, 0, 1, 0, 1, 1), 1, 2, 0, 3), ((1, 0, 1, 0, 0, 1), 1, 3, 0, 2), ((0, 0, 1, 0, 1, 1), 2, 1, 0, 3),
   ((0, 0, 0, 0, 1, 1), 3, 1, 0, 2), ((1, 0, 0, 0, 0, 1), 2, 3, 0, 1), ((0, 0, 0, 0, 0, 1), 3, 2, 0, 1),
   ((1, 1, 0, 1, 0, 0), 1, 2, 3, 0), ((1, 1, 0, 0, 0, 0), 1, 3, 2, 0), ((0, 1, 0, 1, 0, 0), 2, 1, 3, 0),
   ((0, 0, 0, 1, 0, 0), 3, 1, 2, 0), ((1, 0, 0, 0, 0, 0), 2, 3, 1, 0), ((0, 0, 0, 0, 0, 0), 3, 2, 1, 0)]

lemma votes_mem (i : Fin 24) : (vec i, rk i 0, rk i 1, rk i 2, rk i 3) ∈ votes := by
  have h : votes[i.1]? = some (vec i, rk i 0, rk i 1, rk i 2, rk i 3) := by fin_cases i <;> rfl
  exact List.mem_of_getElem? h

lemma place_rk (i : Fin 24) : ∀ x, place (rk i 0, rk i 1, rk i 2, rk i 3) x = rk i x := by
  intro x; fin_cases x <;> rfl

/-- Participation of the deterministic rule. -/
def checkP (s i : ℕ) : Bool :=
  votes.all fun v => [0, 1, 2, 3].all fun w => ((tuplesAt s i).filter fun c => bl s c == w).all fun c =>
    place v.2 (bl (s + 1) (add6 c v.1)) ≤ place v.2 w

lemma j1 : ∀ s < 6, ∀ i < s + 1, checkJ s 1 i = true := by decide +kernel
lemma j12 : ∀ i < 2, checkJ 1 2 i = true := by decide +kernel
lemma j13 : ∀ i < 2, checkJ 1 3 i = true := by decide +kernel
lemma j14 : ∀ i < 2, checkJ 1 4 i = true := by decide +kernel
lemma j15 : ∀ i < 2, checkJ 1 5 i = true := by decide +kernel
lemma j22 : ∀ i < 3, checkJ 2 2 i = true := by decide +kernel
lemma j23 : ∀ i < 3, checkJ 2 3 i = true := by decide +kernel
lemma j24 : ∀ i < 3, checkJ 2 4 i = true := by decide +kernel
lemma e0 : ∀ s < 4, ∀ i < s + 1, checkE s i = true := by decide +kernel
lemma e4a : ∀ i < 2, checkE 4 i = true := by decide +kernel
lemma e4b : checkE 4 2 = true := by decide +kernel
lemma e4c : ∀ i < 2, checkE 4 (i + 3) = true := by decide +kernel

end FourAlternatives
