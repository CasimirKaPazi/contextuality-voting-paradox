/-
  *Bounds on the Loss from Rankings* (`notes/alignment/bounds-on-the-loss.md`), Proposition 5 and the
  lower half of Lemma 1, on `Alignment/LossBounds.lean`.

  Proposition 5. There are k voters i and the candidates x_j = `some j` with j in Fin k, and S = `none`.
  Voter i ranks x_i, x_{i−1}, …, x_{i−r+1}, S, x_{i−r}, …, x_{i+1} (`rW`). At round t + 1 the voters
  answer the last W polls, or all if there are fewer, by the leader rule; `score` is the sum of the
  tallies. The next poll has a candidate of the highest score as leader and one of the highest score
  among the others as challenger, with any rule for ties (`Play`). `X n` is x_{n mod k}.

  * `polls`: for W ≥ 1, 2r > W + 3, k > 2W + 1 and k > r, the poll of every round t is (x_t, x_{t+1}) if
    the first is (x_0, x_1). So S never leads (`never_leads`).
  * `condorcet`, `fits`, `total`, `total_S`, `loss`: S beats every x_j by k − 2r, the utilities fit the
    rankings, and every lottery on the x_j loses k(1 − η) − r in total against S.
  * `no_bound`: for every W and every ε > 0 there are k, r and η for which the loss per voter exceeds
    1 − ε.
  * `lemma1_lower`: **Lemma 1**, the lower half, for any rankings with ties: the loss against b comes as
    close as wanted to the expected share of voters who prefer b, with utilities that fit.
-/
module

public import Mathlib
public import Alignment.LossBounds

@[expose] public section

open Finset

namespace WindowMemory

open LeaderVariants StrategyLottery LossBounds

variable {k : ℕ} [NeZero k]

/-! ### The cycle -/

/-- The candidate with the number n, counted round the cycle. -/
def X (k : ℕ) [NeZero k] (n : ℕ) : Fin k := Fin.ofNat k n

lemma X_val (n : ℕ) : (X k n : ℕ) = n % k := rfl

lemma X_add (m n : ℕ) : X k (m + n) = X k m + X k n := by
  apply Fin.ext
  rw [Fin.val_add, X_val, X_val, X_val, Nat.add_mod]

omit [NeZero k] in
lemma val_sub (s e : Fin k) :
    ((s - e : Fin k) : ℕ) = if (e : ℕ) ≤ s then (s : ℕ) - e else k + s - e := by
  have h1 := s.isLt
  have h2 := e.isLt
  rw [Fin.sub_def]
  change (k - (e : ℕ) + s) % k = _
  split_ifs with h
  · rw [show k - (e : ℕ) + s = (s - e) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show k - (e : ℕ) + s = k + s - e by omega, Nat.mod_eq_of_lt (by omega)]

omit [NeZero k] in
lemma sub_lt_iff {s e : Fin k} (he : (e : ℕ) ≠ 0) : ((s - e : Fin k) : ℕ) < s ↔ e ≤ s := by
  have h1 := s.isLt
  have h2 := e.isLt
  rw [val_sub, Fin.le_def]
  split_ifs <;> omega

lemma card_shift (j : Fin k) (P : Fin k → Prop) [DecidablePred P] :
    (univ.filter fun i => P (i - j)).card = (univ.filter P).card := by
  refine card_nbij' (fun i => i - j) (fun a => a + j) (fun i hi => by simpa using hi)
    (fun a ha => by simpa using ha) (fun i _ => by simp) (fun a _ => by simp)

omit [NeZero k] in
lemma card_ge {r : ℕ} (hr : r < k) : (univ.filter fun s : Fin k => r ≤ (s : ℕ)).card = k - r := by
  rw [← Fin.card_Ici (⟨r, hr⟩ : Fin k)]
  congr 1
  ext s
  simp [Fin.le_def]

omit [NeZero k] in
lemma card_lt {r : ℕ} (hr : r < k) : (univ.filter fun s : Fin k => (s : ℕ) < r).card = r := by
  have h := Fin.card_Iio (⟨r, hr⟩ : Fin k)
  rw [show ((⟨r, hr⟩ : Fin k) : ℕ) = r from rfl] at h
  rw [← h]
  congr 1
  ext s
  simp [Fin.lt_def]

/-! ### The electorate and its polls -/

/-- The place of a candidate d steps below the favourite, with S after the first r. -/
def rkW (r d : ℕ) : ℕ := if d < r then d else d + 1

lemma rkW_lt {r d d' : ℕ} : rkW r d < rkW r d' ↔ d < d' := by unfold rkW; split_ifs <;> omega

/-- The rankings. -/
def rW (r : ℕ) (i : Fin k) : Option (Fin k) → ℕ
  | none => r
  | some j => rkW r ((i - j : Fin k) : ℕ)

/-- S has k − r approvals at every poll led by some x_a. -/
lemma tally_S {r : ℕ} (hr : r < k) (a : Fin k) (R : Option (Fin k)) :
    tally (rW r) (some a) R none = k - r := by
  rw [tally_other _ _ _ _ (by simp)]
  have h : ∀ i : Fin k, rW r i none < rW r i (some a) ↔ r ≤ ((i - a : Fin k) : ℕ) := fun i => by
    simp only [rW, rkW]; split_ifs <;> omega
  simp only [h]
  rw [card_shift a fun s => r ≤ (s : ℕ), card_ge hr]

/-- At the poll (x_a, x_{a+1}), x_b has k − e approvals if it is e ≥ 1 steps ahead of the leader, and
    the leader has one. -/
lemma tally_x (hk : 1 < k) (r : ℕ) (a b : Fin k) :
    tally (rW r) (some a) (some (a + X k 1)) (some b) =
      if ((b - a : Fin k) : ℕ) = 0 then 1 else k - ((b - a : Fin k) : ℕ) := by
  have h1 : (X k 1 : ℕ) = 1 := by rw [X_val, Nat.mod_eq_of_lt hk]
  split_ifs with h0
  · obtain rfl : b = a := sub_eq_zero.1 (Fin.ext (by rw [h0]; rfl))
    rw [tally_leader]
    have h : ∀ i : Fin k, rW r i (some b) < rW r i (some (b + X k 1)) ↔ i - b = 0 := fun i => by
      simp only [rW, rkW_lt]
      rw [show i - (b + X k 1) = (i - b) - X k 1 by abel, val_sub (i - b) (X k 1), h1, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
    simp only [h]
    rw [card_shift b fun s => s = 0, filter_eq' univ (0 : Fin k)]
    simp
  · rw [tally_other _ _ _ _ fun h => h0 (by rw [Option.some.inj h, sub_self]; rfl)]
    have h : ∀ i : Fin k, rW r i (some b) < rW r i (some a) ↔ b - a ≤ i - a := fun i => by
      simp only [rW, rkW_lt]
      rw [show i - b = (i - a) - (b - a) by abel]
      exact sub_lt_iff h0
    simp only [h]
    rw [card_shift a fun s => b - a ≤ s, ← Fin.card_Ici (b - a)]
    congr 1
    ext s
    simp

/-! ### The sums over the polls in memory -/

/-- What a candidate c steps ahead of the latest leader has at the poll i rounds back. -/
def g (k c i : ℕ) : ℕ := if (c + i) % k = 0 then 1 else k - (c + i) % k

omit [NeZero k] in
/-- A candidate that led l < w rounds ago stays below x_{j+2}. -/
lemma led_lt {w l : ℕ} (hl : l < w) (hk : 2 * w + 1 < k) :
    ∑ i ∈ range w, (if i < l then (l : ℤ) - i else if i = l then 1 else k - i + l) <
      ∑ i ∈ range w, ((k : ℤ) - 2 - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, w = l + 1 + m := ⟨w - (l + 1), by omega⟩
  rw [← sub_pos, ← sum_sub_distrib, sum_range_add, sum_range_succ]
  have e1 : ∑ i ∈ range l, ((k : ℤ) - 2 - i - if i < l then (l : ℤ) - i else if i = l then 1 else
      k - i + l) = l * (k - 2 - l) := by
    rw [sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)], sum_congr rfl fun (i : ℕ) _ =>
      show (k : ℤ) - 2 - (i : ℤ) - ((l : ℤ) - (i : ℤ)) = k - 2 - l by ring, sum_const, card_range, nsmul_eq_mul]
  have e2 : ∑ i ∈ range m, ((k : ℤ) - 2 - (l + 1 + i : ℕ) - if l + 1 + i < l then
      (l : ℤ) - (l + 1 + i : ℕ) else if l + 1 + i = l then 1 else k - (l + 1 + i : ℕ) + l) =
      m * -(l + 2) := by
    rw [sum_congr rfl fun i _ => show _ = (-(l + 2) : ℤ) by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring, sum_const, card_range,
      nsmul_eq_mul]
  rw [e1, e2, ite_eq_right (lt_irrefl l), ite_eq_left rfl]
  have hk' : (2 * l + 2 * m + 4 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 * l + 2 * m + 4 ≤ k)
  have h1 : (0 : ℤ) ≤ l * (k - (2 * l + 2 * m + 4)) :=
    mul_nonneg (Int.natCast_nonneg l) (by linarith)
  have h2 : (0 : ℤ) ≤ l * m := by positivity
  have h3 : (0 : ℤ) ≤ l * l := by positivity
  nlinarith

omit [NeZero k] in
/-- Every candidate other than x_{j+1} and x_{j+2} stays below x_{j+2}. -/
lemma other_lt {w c : ℕ} (hw : 1 ≤ w) (hk : 2 * w + 1 < k) (hc : c < k) (h1 : c ≠ 1) (h2 : c ≠ 2) :
    ∑ i ∈ range w, g k c i < ∑ i ∈ range w, g k 2 i := by
  have hg : ∀ c i, 1 ≤ c → c + i < k → (g k c i : ℤ) = k - c - i := fun c i hc hi => by
    unfold g
    rw [Nat.mod_eq_of_lt hi, ite_eq_right (by omega), Nat.cast_sub hi.le]
    push_cast; ring
  have e2 : ∑ i ∈ range w, (g k 2 i : ℤ) = ∑ i ∈ range w, ((k : ℤ) - 2 - i) :=
    sum_congr rfl fun i hi => by
      have := mem_range.1 hi
      rw [hg 2 i (by norm_num) (by omega)]; norm_num
  zify
  rw [e2]
  by_cases h : c = 0 ∨ k < c + w
  · -- the candidate led at a poll in memory
    obtain ⟨l, hl, hlc⟩ : ∃ l < w, (c = 0 ∧ l = 0) ∨ (0 < c ∧ c + l = k) := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · exact ⟨0, by omega, Or.inl ⟨h0, rfl⟩⟩
      · exact ⟨k - c, by omega, Or.inr ⟨h0, by omega⟩⟩
    refine lt_of_le_of_lt (le_of_eq (sum_congr rfl fun i hi => ?_)) (led_lt hl hk)
    have hi' := mem_range.1 hi
    have hmod : (c + i) % k = if i < l then c + i else i - l := by
      rcases hlc with ⟨rfl, rfl⟩ | ⟨h0, h⟩
      · rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · split_ifs with h3
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [show c + i = (i - l) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    unfold g
    rw [hmod]
    rcases lt_trichotomy i l with h3 | h3 | h3
    · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_right (by omega)]
      push_cast [show c + i ≤ k by omega]
      have : (c : ℤ) + l = k := by exact_mod_cast (by omega : c + l = k)
      linarith
    · subst h3
      simp
    · rw [ite_eq_right h3.not_gt, ite_eq_right h3.not_gt, ite_eq_right h3.ne',
        ite_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_sub h3.le]
      ring
  · push Not at h
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun i hi => ?_
    have := mem_range.1 hi
    rw [hg c i (by omega) (by omega)]
    have : (3 : ℤ) ≤ c := by exact_mod_cast (by omega : 3 ≤ c)
    linarith

omit [NeZero k] in
/-- x_{j+2} stays below x_{j+1}. -/
lemma second_lt {w : ℕ} (hw : 1 ≤ w) (hk : 2 * w + 1 < k) :
    ∑ i ∈ range w, g k 2 i < ∑ i ∈ range w, g k 1 i := by
  refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun i hi => ?_
  have := mem_range.1 hi
  unfold g
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

omit [NeZero k] in
/-- S stays below x_{j+2}. -/
lemma S_lt {w r : ℕ} (hw : 1 ≤ w) (hk : 2 * w + 1 < k) (hr : w + 3 < 2 * r) (hrk : r < k) :
    w * (k - r) < ∑ i ∈ range w, g k 2 i := by
  have e : ∀ n ≤ w, (2 * ∑ i ∈ range n, (g k 2 i : ℤ)) = n * (2 * k - 3 - n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih (by omega)]
      unfold g
      rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  have h := e w le_rfl
  have h1 : (w : ℤ) + 3 < 2 * r := by exact_mod_cast hr
  have h2 : (0 : ℤ) < w := by exact_mod_cast hw
  zify [hrk.le]
  nlinarith [mul_pos h2 (sub_pos.2 h1)]

/-! ### The play -/

/-- The score of x after round t: the tallies of the last W polls, or of all if there are fewer. -/
def score (r W : ℕ) (L R : ℕ → Option (Fin k)) (t : ℕ) (x : Option (Fin k)) : ℕ :=
  ∑ i ∈ range (min W (t + 1)), tally (rW r) (L (t - i)) (R (t - i)) x

/-- A play with a memory of W polls and any rule for ties, from the poll (x_0, x_1). -/
structure Play (r W : ℕ) (L R : ℕ → Option (Fin k)) : Prop where
  startL : L 0 = some (X k 0)
  startR : R 0 = some (X k 1)
  lead : ∀ t x, score r W L R t x ≤ score r W L R t (L (t + 1))
  other : ∀ t, R (t + 1) ≠ L (t + 1)
  second : ∀ t x, x ≠ L (t + 1) → score r W L R t x ≤ score r W L R t (R (t + 1))

/-- **Proposition 5**: the poll of round t is (x_t, x_{t+1}), whatever the rule for ties. -/
theorem polls {r W : ℕ} (hW : 1 ≤ W) (hr : W + 3 < 2 * r) (hk : 2 * W + 1 < k) (hrk : r < k)
    {L R : ℕ → Option (Fin k)} (h : Play r W L R) :
    ∀ t, L t = some (X k t) ∧ R t = some (X k (t + 1)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · exact ⟨h.startL, h.startR⟩
    set w := min W (t + 1) with hw
    have hw1 : 1 ≤ w := by omega
    have hwW : w ≤ W := min_le_left _ _
    have hwt : w ≤ t + 1 := min_le_right _ _
    -- the scores
    have hS : score r W L R t none = w * (k - r) := by
      unfold score
      rw [← hw, sum_congr rfl fun i hi => by
        rw [(ih (t - i) (by omega)).1, tally_S hrk], sum_const, card_range, smul_eq_mul]
    have hx : ∀ b : Fin k, score r W L R t (some b) =
        ∑ i ∈ range w, g k ((b - X k t : Fin k) : ℕ) i := by
      intro b
      unfold score
      rw [← hw]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      obtain ⟨h1, h2⟩ := ih (t - i) (by omega)
      have e : b - X k (t - i) = (b - X k t) + X k i := by
        have := X_add (k := k) (t - i) i
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [this]; abel
      rw [h1, h2, X_add, tally_x (by omega), e, Fin.val_add, X_val, Nat.mod_eq_of_lt (a := i)
        (by omega)]
      rfl
    have hplace : ∀ c < k, ∀ b : Fin k, ((b - X k t : Fin k) : ℕ) = c ↔ b = X k (t + c) := by
      intro c hc b
      rw [X_add, ← sub_eq_iff_eq_add', Fin.ext_iff, X_val, Nat.mod_eq_of_lt hc]
    have h1 : score r W L R t (some (X k (t + 1))) = ∑ i ∈ range w, g k 1 i := by
      rw [hx, (hplace 1 (by omega) _).2 rfl]
    have h2 : score r W L R t (some (X k (t + 2))) = ∑ i ∈ range w, g k 2 i := by
      rw [hx, (hplace 2 (by omega) _).2 rfl]
    have h12 := second_lt (k := k) hw1 (by omega)
    -- all but the two are below x_{t+2}
    have hrest : ∀ x, x ≠ some (X k (t + 1)) → x ≠ some (X k (t + 2)) →
        score r W L R t x < score r W L R t (some (X k (t + 2))) := by
      intro x hx1 hx2
      rw [h2]
      rcases x with _ | b
      · rw [hS]; exact S_lt hw1 (by omega) (by omega) hrk
      · rw [hx]
        refine other_lt hw1 (by omega) (b - X k t).isLt (fun e => hx1 ?_) fun e => hx2 ?_
        · rw [(hplace 1 (by omega) b).1 e]
        · rw [(hplace 2 (by omega) b).1 e]
    have hL : L (t + 1) = some (X k (t + 1)) := by
      by_contra hne
      have h3 := h.lead t (some (X k (t + 1)))
      by_cases h4 : L (t + 1) = some (X k (t + 2))
      · rw [h4, h1, h2] at h3; omega
      · have := hrest _ hne h4
        rw [h1] at h3; rw [h2] at this; omega
    refine ⟨hL, ?_⟩
    by_contra hne
    have hne2 : some (X k (t + 2)) ≠ L (t + 1) := by
      rw [hL]; intro e
      rw [e] at h2
      rw [h1] at h2; omega
    have h3 := h.second t _ hne2
    have := hrest _ (hL ▸ h.other t) hne
    omega

/-- S never leads and is never the challenger. -/
theorem never_leads {r W : ℕ} (hW : 1 ≤ W) (hr : W + 3 < 2 * r) (hk : 2 * W + 1 < k) (hrk : r < k)
    {L R : ℕ → Option (Fin k)} (h : Play r W L R) (t : ℕ) : L t ≠ none ∧ R t ≠ none := by
  obtain ⟨h1, h2⟩ := polls hW hr hk hrk h t
  rw [h1, h2]
  exact ⟨by simp, by simp⟩

/-! ### The loss -/

/-- S beats every x_j by k − 2r. -/
theorem condorcet {r : ℕ} (hrk : r < k) (j : Fin k) :
    mg (rW r) none (some j) = (k : ℤ) - 2 * r := by
  have h1 : ∀ i : Fin k, rW r i none < rW r i (some j) ↔ r ≤ ((i - j : Fin k) : ℕ) := fun i => by
    simp only [rW, rkW]; split_ifs <;> omega
  have h2 : ∀ i : Fin k, rW r i (some j) < rW r i none ↔ ((i - j : Fin k) : ℕ) < r := fun i => by
    simp only [rW, rkW]; split_ifs <;> omega
  unfold mg
  simp only [h1, h2]
  rw [card_shift j fun s => r ≤ (s : ℕ), card_shift j fun s => (s : ℕ) < r, card_ge hrk, card_lt hrk,
    Nat.cast_sub hrk.le]
  ring

/-- The utilities: 1 for the first r, 1 − η for S, 0 for the rest. -/
def uW (r : ℕ) (η : ℝ) (i : Fin k) : Option (Fin k) → ℝ
  | none => 1 - η
  | some j => if ((i - j : Fin k) : ℕ) < r then 1 else 0

omit [NeZero k] in
/-- They fit the rankings. -/
theorem fits {r : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (i : Fin k) (x y : Option (Fin k))
    (h : rW r i x < rW r i y) : uW r η i y ≤ uW r η i x := by
  cases x <;> cases y <;> simp only [rW, uW, rkW] at h ⊢ <;> (try split_ifs at h ⊢) <;>
    linarith

theorem total {r : ℕ} (hrk : r < k) (η : ℝ) (j : Fin k) : ∑ i, uW r η i (some j) = r := by
  simp only [uW]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one,
    card_shift j fun s => (s : ℕ) < r, card_lt hrk]

omit [NeZero k] in
theorem total_S (r : ℕ) (η : ℝ) : ∑ i : Fin k, uW r η i none = k * (1 - η) := by
  simp only [uW, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Every lottery on the x_j loses k(1 − η) − r in total against S. -/
theorem loss {r : ℕ} (hrk : r < k) (η : ℝ) {q : Option (Fin k) → ℝ} (hq1 : ∑ x, q x = 1)
    (hqS : q none = 0) : lossAgainst (uW r η) q none = k * (1 - η) - r := by
  rw [lossAgainst_eq _ hq1, Fintype.sum_option, hqS, zero_mul, zero_add]
  have h : ∀ j, q (some j) * ∑ i, (uW r η i none - uW r η i (some j)) =
      q (some j) * (k * (1 - η) - r) := fun j => by rw [sum_sub_distrib, total hrk, total_S]
  rw [Fintype.sum_option, hqS, zero_add] at hq1
  rw [sum_congr rfl fun j _ => h j, ← sum_mul, hq1, one_mul]

omit [NeZero k] in
/-- **Proposition 5**, the last sentence: for every W the loss per voter comes as close to the whole
    scale as wanted, with r = W + 2 and k large. The conditions of `polls`, S as Condorcet winner and S
    with the largest total all hold. -/
theorem no_bound (W : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ (k r : ℕ) (η : ℝ), W + 3 < 2 * r ∧
    2 * W + 1 < k ∧ 2 * r < k ∧ 0 < η ∧ (r : ℝ) ≤ k * (1 - η) ∧
      1 - ε < (k * (1 - η) - r) / k := by
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (((W : ℝ) + 2) / δ)
  set k := N + 2 * W + 5 with hk
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast (by omega : N ≤ k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (W : ℝ) + 2 < k * δ := by
    rw [div_lt_iff₀ hδ0] at hN
    exact hN.trans_le (mul_le_mul_of_nonneg_right hkN hδ0.le)
  refine ⟨k, W + 2, δ, by omega, by omega, by omega, hδ0, ?_, ?_⟩
  · push_cast; nlinarith
  · rw [lt_div_iff₀ hk0]
    push_cast; nlinarith

/-! ### Lemma 1, the lower half -/

/-- **Lemma 1**, the lower half. For rankings with ties, a lottery p and a candidate b there are
    utilities between 0 and 1 that fit the rankings and for which p loses against b at least the
    expected number of voters who prefer b to the candidate drawn, less ε per voter. -/
theorem lemma1_lower {V C : Type*} [Fintype V] [Fintype C] (ρ : V → C → ℕ) {p : C → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (b : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : V → C → ℝ, (∀ v x, 0 ≤ u v x ∧ u v x ≤ 1) ∧ (∀ v x y, ρ v x < ρ v y ↔ u v y < u v x) ∧
      ∑ x, p x * ((univ.filter fun v => ρ v b < ρ v x).card : ℝ) - ε * Fintype.card V ≤
        lossAgainst u p b := by
  set δ := min (ε / 2) (1 / 3) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 3 := min_le_right _ _
  -- the place of x on a scale from 0 to 1
  let q : V → C → ℝ := fun v x => (ρ v x : ℝ) / ((∑ y, ρ v y : ℕ) + 1)
  have hD : ∀ v, (0 : ℝ) < (∑ y, ρ v y : ℕ) + 1 := fun v => by positivity
  have hq0 : ∀ v x, 0 ≤ q v x := fun v x => div_nonneg (Nat.cast_nonneg _) (hD v).le
  have hq1 : ∀ v x, q v x ≤ 1 := fun v x => by
    refine (div_le_one (hD v)).2 ?_
    have : ρ v x ≤ ∑ y, ρ v y := single_le_sum (fun y _ => Nat.zero_le _) (mem_univ x)
    have : (ρ v x : ℝ) ≤ (∑ y, ρ v y : ℕ) := by exact_mod_cast this
    linarith
  have hq : ∀ v x y, q v x < q v y ↔ ρ v x < ρ v y := fun v x y => by
    simp only [q]; rw [div_lt_div_iff_of_pos_right (hD v), Nat.cast_lt]
  let u : V → C → ℝ := fun v x => if ρ v x ≤ ρ v b then 1 - δ * q v x else δ * (1 - q v x)
  have hdq : ∀ v x, 0 ≤ δ * q v x ∧ δ * q v x ≤ δ := fun v x =>
    ⟨mul_nonneg hδ0.le (hq0 v x), mul_le_of_le_one_right hδ0.le (hq1 v x)⟩
  refine ⟨u, fun v x => ?_, fun v x y => ?_, ?_⟩
  · have := hdq v x
    simp only [u]; split_ifs <;> constructor <;> linarith
  · have hx := hdq v x
    have hy := hdq v y
    have hm : δ * q v x < δ * q v y ↔ ρ v x < ρ v y := by rw [mul_lt_mul_iff_right₀ hδ0, hq]
    simp only [u]
    split_ifs with h1 h2 h2
    · rw [← hm]; constructor <;> intro h <;> linarith
    · exact ⟨fun h => by omega, fun h => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by omega⟩
    · rw [← hm]; constructor <;> intro h <;> linarith
  · rw [lossAgainst_eq u hp1]
    have hstep : ∀ x, ((univ.filter fun v => ρ v b < ρ v x).card : ℝ) - ε * Fintype.card V ≤
        ∑ v, (u v b - u v x) := fun x => by
      have e : ((univ.filter fun v => ρ v b < ρ v x).card : ℝ) - ε * Fintype.card V =
          ∑ v, ((if ρ v b < ρ v x then (1 : ℝ) else 0) - ε) := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm ε]
        simp
      rw [e]
      refine sum_le_sum fun v _ => ?_
      have hx := hdq v x
      have hb := hdq v b
      simp only [u]
      rw [ite_eq_left (le_refl (ρ v b))]
      split_ifs with h1 h2 h2
      · omega
      · linarith
      · linarith
      · omega
    calc _ = ∑ x, p x * (((univ.filter fun v => ρ v b < ρ v x).card : ℝ) -
          ε * Fintype.card V) := by
          simp only [mul_sub, sum_sub_distrib]
          rw [← sum_mul, hp1, one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (hp0 x)

end WindowMemory
