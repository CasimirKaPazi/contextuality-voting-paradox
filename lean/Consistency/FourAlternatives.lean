/-
  *Consistency as an Extension Problem*, Section 3f, four alternatives: the certificate at seven
  voters for lotteries ("Lotteries, seven voters"), and the profile that rules out neutral rules
  from two voters ("Neutral rules").

  Encoding as in `ConsistencyCertificates.lean`, with four alternatives a, b, c, d (`Fin 4`): a
  profile counts the voters holding each of the 24 rankings, listed in lexicographic order
  (`rk` gives the position of each alternative), `pref p x y` is the number of voters ranking x
  above y, and `CW p x` says that x is the Condorcet winner. A lottery rule is given on all
  profiles, and its conditions are asked for electorates of at most N voters: lotteries (`Lot`),
  the Condorcet winner elected with probability 1 (`CondLot`), and the join inequality (J) of
  Section 3c (`ConsLot`), L(p + q)(a) ≥ L(p)(a) + L(q)(a) − 1, which by Lemma 3 of *Four Levels*
  (`Couplings.lemma3`) is the existence of joint draws on every join.

  * `rot`, `rot_rk`: the renaming a → b → c → d → a acting on the rankings.
  * `q`, `p`: the cycle of four voters abcd, bcda, cdab, dabc, and the three-voter electorate
    p_a = {abdc, adcb, dacb} with its renamings p_b, p_c, p_d (`q_rot`, `p_rot`: the renaming
    fixes q and takes p_x to the next one).
  * `star`: p_x has the Condorcet winner x, and p_x + q the alternative before x in the cycle
    (d for a, a for b, and so on). The facts are decided for the four witnesses.
  * `lot7`: **no lottery rule on electorates of up to seven voters elects the Condorcet winner
    with probability 1 and satisfies (J)**: (J) gives L(q)(x) ≤ L(p_x + q)(x) = 0 for every x.
  * `no_neutral2`: at the two-voter profile {abcd, badc}, fixed by the renaming that exchanges a
    with b and c with d (`sw`, `sw_rk`), no rule that commutes with that renaming elects
    anybody, since the renaming fixes no alternative.

  Not here: the existence side (a lottery rule in halves up to six voters and a deterministic
  rule up to four, found by `scripts/consistency/four_alternatives.py`), that no deterministic
  rule exists from five voters (computed only), that there are six stars and none within six
  voters (computed), and that a neutral rule exists for one voter.
-/

module

public import Mathlib

@[expose] public section

namespace FourAlternatives

/-- Positions of a, b, c, d in the 24 rankings, in lexicographic order abcd, abdc, …, dcba. -/
def rk : Fin 24 → Fin 4 → ℕ :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 3, 1, 2], ![0, 2, 3, 1], ![0, 3, 2, 1],
    ![1, 0, 2, 3], ![1, 0, 3, 2], ![2, 0, 1, 3], ![3, 0, 1, 2], ![2, 0, 3, 1], ![3, 0, 2, 1],
    ![1, 2, 0, 3], ![1, 3, 0, 2], ![2, 1, 0, 3], ![3, 1, 0, 2], ![2, 3, 0, 1], ![3, 2, 0, 1],
    ![1, 2, 3, 0], ![1, 3, 2, 0], ![2, 1, 3, 0], ![3, 1, 2, 0], ![2, 3, 1, 0], ![3, 2, 1, 0]]

/-- An anonymous profile: the number of voters with each ranking. -/
abbrev Prof := Fin 24 → ℕ

def size (p : Prof) : ℕ := ((List.finRange 24).map p).sum

/-- The number of voters ranking x above y. -/
def pref (p : Prof) (x y : Fin 4) : ℕ :=
  ((List.finRange 24).map fun i => if rk i x < rk i y then p i else 0).sum

/-- x is the Condorcet winner of p. -/
def CW (p : Prof) (x : Fin 4) : Prop := ∀ y, y ≠ x → pref p y x < pref p x y

instance (p : Prof) (x : Fin 4) : Decidable (CW p x) := by
  unfold CW
  infer_instance

/-! ### Lotteries -/

/-- A lottery at every electorate of up to N voters. -/
def Lot (N : ℕ) (L : Prof → Fin 4 → ℝ) : Prop :=
  ∀ p, size p ≤ N → (∀ x, 0 ≤ L p x) ∧ ∑ x, L p x = 1

/-- The Condorcet winner gets probability 1. -/
def CondLot (N : ℕ) (L : Prof → Fin 4 → ℝ) : Prop := ∀ p x, size p ≤ N → CW p x → L p x = 1

/-- The join inequality (J) of Section 3c, for joins of up to N voters. -/
def ConsLot (N : ℕ) (L : Prof → Fin 4 → ℝ) : Prop :=
  ∀ p q, 0 < size p → 0 < size q → size (p + q) ≤ N → ∀ a, L p a + L q a - 1 ≤ L (p + q) a

/-! ### The star around the cycle of four voters -/

/-- The renaming a → b → c → d → a on the rankings. -/
def rot : Fin 24 → Fin 24 :=
  ![9, 8, 11, 10, 6, 7, 15, 14, 17, 16, 12, 13, 21, 20, 23, 22, 18, 19, 0, 1, 2, 3, 4, 5]

lemma rot_rk : ∀ i x, rk (rot i) (x + 1) = rk i x := by decide

/-- The cycle of four voters abcd, bcda, cdab, dabc. -/
def q : Prof := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]

/-- The three-voter witnesses: p_a = {abdc, adcb, dacb} and its renamings. -/
def p : Fin 4 → Prof :=
  ![![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1]]

/-- The renaming fixes the cycle. -/
lemma q_rot : ∀ i, q (rot i) = q i := by decide

/-- The renaming takes each witness to the next. -/
lemma p_rot : ∀ x i, p (x + 1) (rot i) = p x i := by decide

/-- **The star**: p_x elects x, and p_x + q has the Condorcet winner before x in the cycle. -/
lemma star : ∀ x : Fin 4, size (p x) = 3 ∧ CW (p x) x ∧ CW (p x + q) (x - 1) := by decide

lemma size_q : size q = 4 := by decide

lemma sub_one_ne : ∀ x : Fin 4, x ≠ x - 1 := by decide

lemma size_pq : ∀ x : Fin 4, size (p x + q) = 7 := by decide

/-- **Lotteries, seven voters.** No anonymous lottery rule on electorates of up to seven voters
gives the Condorcet winner probability 1 and satisfies the join inequality. -/
theorem lot7 : ¬ ∃ L : Prof → Fin 4 → ℝ, Lot 7 L ∧ CondLot 7 L ∧ ConsLot 7 L := by
  rintro ⟨L, hL, hD, hJ⟩
  have zero : ∀ x, L q x = 0 := by
    intro x
    obtain ⟨hs, hx, hu⟩ := star x
    have h1 : L (p x) x = 1 := hD _ _ (by omega) hx
    have h2 : L (p x + q) (x - 1) = 1 := hD _ _ (by rw [size_pq]) hu
    obtain ⟨hn, hsum⟩ := hL (p x + q) (by rw [size_pq])
    -- the winner before x takes all the probability, so x has none at p_x + q
    have h3 : L (p x + q) x = 0 := by
      have hne : x ≠ x - 1 := sub_one_ne x
      have := Finset.add_le_sum (s := Finset.univ) (f := L (p x + q)) (fun y _ => hn y)
        (Finset.mem_univ x) (Finset.mem_univ (x - 1)) hne
      linarith [hn x]
    have hj := hJ (p x) q (by omega) (by rw [size_q]; norm_num) (by rw [size_pq]) x
    linarith [(hL q (by rw [size_q]; norm_num)).1 x]
  have := (hL q (by rw [size_q]; norm_num)).2
  simp [zero] at this

/-! ### Neutral rules -/

/-- The renaming that exchanges a with b and c with d, on the rankings. -/
def sw : Fin 24 → Fin 24 :=
  ![7, 6, 10, 11, 8, 9, 1, 0, 4, 5, 2, 3, 20, 21, 18, 19, 23, 22, 14, 15, 12, 13, 17, 16]

/-- The same renaming on the alternatives. -/
def swA : Fin 4 → Fin 4 := ![1, 0, 3, 2]

lemma sw_rk : ∀ i x, rk (sw i) (swA x) = rk i x := by decide

/-- The two-voter profile {abcd, badc}. -/
def two : Prof := ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **No neutral rule from two voters**: the profile {abcd, badc} is fixed by the renaming, which
fixes no alternative. Here a rule commutes with the renaming if renaming the profile (the voter
with ranking i takes ranking sw i; sw is an involution) renames the winner. -/
theorem no_neutral2 : ¬ ∃ W : Prof → Fin 4, W (fun i => two (sw i)) = swA (W two) := by
  rintro ⟨W, h⟩
  rw [show (fun i => two (sw i)) = two by funext i; revert i; decide] at h
  revert h
  generalize W two = w
  revert w
  decide

end FourAlternatives
