/-
  *Borda and Score under a Common Rationale*
  (`notes/strategy/strategic-information/borda-score.md`), Propositions 1 to 4.

  Setting. Candidates form a finite type A with m elements. A Borda ballot is a
  bijection b : A ≃ Fin m (the score of x is b x), a score ballot gives each
  candidate a score in [0, k]. The value of a ballot s at a poll is
  Σ_x c(x) s(x), with the coefficients c of *The Common Rationale*, Section 2.
  Voters form a finite type V; a voter's preference gives each candidate a
  position (smaller is better), strict as in `LeaderRule.lean`.

  * Proposition 1 (any weights). `borda_le`: a Borda ballot whose scores go up
    with c (`Monovary`) is a best Borda ballot (the rearrangement inequality);
    `borda_eq_iff`: another ballot is as good exactly when its scores also go
    up with c, that is, ranks the candidates in the order of c
    (`monovary_iff`); `exists_borda_best`: such a ballot exists. `score_le`,
    `score_eq`: the best score ballot gives k where c > 0 and 0 where c < 0,
    uniquely when no coefficient vanishes.
  * Proposition 2 (three candidates). In the corner the Borda ballot is a
    function of the score ballot (`borda_of_score`). With four candidates
    neither ballot is a function of the other (`four_borda_not_score`,
    `four_score_not_borda`).
  * Proposition 3. `no_self_confirming`: if every Borda ballot gives the two
    front-runners the scores m − 1 and 0, in either order, then the poll does
    not confirm itself: a₂ is not ahead of every other candidate while behind
    a₁. The order of the middle is arbitrary.
  * Proposition 4 (three candidates). `next_poll`: with the corner ballots, the
    majority winner w of a₁ against a₂ gets more points than the third
    candidate x, who gets more than the loser; the next poll is (w, x).
    `walk_condorcet`: if there is a Condorcet winner, it leads after at most two
    rounds and keeps the lead; `walk_cycle`: without one, the leader changes at
    every round after the first, to a candidate that beats it.

  The best replies in the corner are taken as definitions for Propositions 2
  to 4 (`bordaC`, `scoreC`), as in `LeaderRule.lean`. Not here: the counts and
  entropies of Section 3, which are computed, and that the best replies of
  Proposition 1 are those of the corner.
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace BordaScore

/-! ### Proposition 1 -/

section Prop1

variable {A : Type*} [Fintype A] {m : ℕ}

/-- The scores of a Borda ballot. -/
def sc (b : A ≃ Fin m) (x : A) : ℝ := ((b x : ℕ) : ℝ)

/-- The value of a ballot. -/
def val (c s : A → ℝ) : ℝ := ∑ x, c x * s x

/-- **The best Borda ballot** (the rearrangement inequality). -/
theorem borda_le (c : A → ℝ) {b : A ≃ Fin m} (hb : Monovary (sc b) c) (b' : A ≃ Fin m) :
    val c (sc b') ≤ val c (sc b) := by
  have h := hb.sum_comp_perm_mul_le_sum_mul (σ := b.trans b'.symm |>.symm)
  have e : ∀ x, sc b ((b.trans b'.symm).symm x) = sc b' x := fun x => by simp [sc]
  simp only [e] at h
  simpa [val, mul_comm] using h

theorem borda_eq_iff (c : A → ℝ) {b : A ≃ Fin m} (hb : Monovary (sc b) c) (b' : A ≃ Fin m) :
    val c (sc b') = val c (sc b) ↔ Monovary (sc b') c := by
  have h := hb.sum_comp_perm_mul_eq_sum_mul_iff (σ := b.trans b'.symm |>.symm)
  have e : (sc b ∘ (b.trans b'.symm).symm) = sc b' := funext fun x => by simp [sc]
  have e' : ∀ x, sc b ((b.trans b'.symm).symm x) = sc b' x := fun x => by simp [sc]
  simp only [e', e] at h
  simpa [val, mul_comm] using h

omit [Fintype A] in
/-- Scores of a Borda ballot that go up with c rank by c. -/
lemma monovary_iff (c : A → ℝ) (b : A ≃ Fin m) :
    Monovary (sc b) c ↔ ∀ x y, c x < c y → b x < b y := by
  constructor
  · intro h x y hxy
    have h1 := h hxy
    have hne : b x ≠ b y := fun e => (ne_of_lt hxy) (congrArg c (b.injective e))
    simp only [sc, Nat.cast_le, Fin.val_fin_le] at h1
    exact lt_of_le_of_ne h1 hne
  · intro h x y hxy
    simp only [sc, Nat.cast_le, Fin.val_fin_le]
    exact (h x y hxy).le

/-- A best Borda ballot exists, and it ranks by c. -/
theorem exists_borda_best [DecidableEq A] (c : A → ℝ) (hm : Nonempty (A ≃ Fin m)) :
    ∃ b : A ≃ Fin m, Monovary (sc b) c := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (univ : Finset (A ≃ Fin m)) (fun b => val c (sc b))
    (by obtain ⟨e⟩ := hm; exact ⟨e, mem_univ _⟩)
  refine ⟨b, fun x y hxy => ?_⟩
  by_contra hlt
  push Not at hlt
  have h := hb ((Equiv.swap x y).trans b) (mem_univ _)
  have hxy' : x ≠ y := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
  have hd : val c (sc ((Equiv.swap x y).trans b)) - val c (sc b) =
      (sc b x - sc b y) * (c y - c x) := by
    simp only [val, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (mem_univ x),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hxy'.symm, mem_univ y⟩)]
    rw [Finset.sum_eq_zero fun z hz => by
      simp only [Finset.mem_erase] at hz
      simp [sc, Equiv.swap_apply_of_ne_of_ne hz.2.1 hz.1]]
    simp [sc, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  nlinarith [sub_pos.2 hlt, sub_pos.2 hxy]

/-- The best score ballot: k where the coefficient is positive. -/
noncomputable def scoreBest (k : ℝ) (c : A → ℝ) (x : A) : ℝ := if 0 < c x then k else 0

theorem score_le (k : ℝ) (c s : A → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ k) :
    val c s ≤ val c (scoreBest k c) := by
  refine Finset.sum_le_sum fun x _ => ?_
  unfold scoreBest
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hs x).2 h.le
  · simp only [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hs x).1

theorem score_eq (k : ℝ) (c s : A → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ k) (hc : ∀ x, c x ≠ 0)
    (he : val c s = val c (scoreBest k c)) : s = scoreBest k c := by
  have hle : ∀ x, c x * s x ≤ c x * scoreBest k c x := fun x => by
    unfold scoreBest
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hs x).2 h.le
    · simp only [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hs x).1
  have hall := (Finset.sum_eq_sum_iff_of_le fun x _ => hle x).1 he
  funext x
  have e := hall x (mem_univ x)
  have hcx := hc x
  exact mul_left_cancel₀ hcx e

end Prop1

/-! ### The corner -/

section Corner

variable {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V]

/-- The corner Borda ballot: the preferred front-runner gets m − 1 points, the
    other 0, and the middle candidates 1 to m − 2 in sincere order. -/
def bordaC (p : A → ℕ) (a1 a2 x : A) : ℕ :=
  if x = a1 ∨ x = a2 then (if p x < p (if x = a1 then a2 else a1) then Fintype.card A - 1 else 0)
  else 1 + #{y | y ≠ a1 ∧ y ≠ a2 ∧ p x < p y}

/-- The corner score ballot: k times the approval ballot of the leader rule. -/
def scoreC (k : ℕ) (p : A → ℕ) (a1 a2 x : A) : ℕ :=
  if x = a1 then (if p a1 < p a2 then k else 0) else (if p x < p a1 then k else 0)

end Corner

/-! ### Proposition 2 -/

lemma mid_unique : ∀ a1 a2 x y : Fin 3, a1 ≠ a2 → x ≠ a1 → x ≠ a2 → y ≠ a1 → y ≠ a2 → y = x := by
  decide

lemma bordaC_third {q : Fin 3 → ℕ} {a1 a2 x : Fin 3} (hx1 : x ≠ a1) (hx2 : x ≠ a2) (h12 : a1 ≠ a2) :
    bordaC q a1 a2 x = 1 := by
  have hmid : (univ.filter fun y : Fin 3 => y ≠ a1 ∧ y ≠ a2 ∧ q x < q y) = ∅ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2, h3⟩
    rw [mid_unique a1 a2 x y h12 hx1 hx2 h1 h2] at h3; exact lt_irrefl _ h3
  simp [bordaC, hx1, hx2, hmid]

lemma bordaC_a1 (q : Fin 3 → ℕ) (a1 a2 : Fin 3) :
    bordaC q a1 a2 a1 = if q a1 < q a2 then 2 else 0 := by simp [bordaC]

lemma bordaC_a2 (q : Fin 3 → ℕ) {a1 a2 : Fin 3} (h12 : a1 ≠ a2) :
    bordaC q a1 a2 a2 = if q a2 < q a1 then 2 else 0 := by simp [bordaC, h12.symm]


/-- **Three candidates**: the corner Borda ballot is a function of the corner
    score ballot. -/
theorem borda_of_score {k : ℕ} (hk : 0 < k) {a1 a2 : Fin 3} (h12 : a1 ≠ a2) :
    ∃ F : (Fin 3 → ℕ) → Fin 3 → ℕ, ∀ p : Fin 3 → ℕ, Function.Injective p →
      bordaC p a1 a2 = F (scoreC k p a1 a2) := by
  refine ⟨fun s x => if x = a1 then (if s a1 = k then 2 else 0)
    else if x = a2 then (if s a1 = k then 0 else 2) else 1, fun p hp => ?_⟩
  funext x
  have hk0 : (0 : ℕ) ≠ k := hk.ne
  have hne : p a1 ≠ p a2 := fun e => h12 (hp e)
  have hs1 : scoreC k p a1 a2 a1 = if p a1 < p a2 then k else 0 := by simp [scoreC]
  by_cases hx1 : x = a1
  · subst hx1
    rw [bordaC_a1]
    by_cases h : p x < p a2 <;> simp [hs1, h, hk0]
  · by_cases hx2 : x = a2
    · subst hx2
      rw [bordaC_a2 p h12]
      by_cases h : p a1 < p x
      · have : ¬ p x < p a1 := by omega
        simp [hx1, hs1, h, this]
      · have : p x < p a1 := by omega
        simp [hx1, hs1, h, this, hk0]
    · rw [bordaC_third hx1 hx2 h12]
      simp [hx1, hx2]

/-- **Four candidates**: the score ballot is not a function of the Borda
    ballot. -/
theorem four_score_not_borda :
    ∃ p q : Fin 4 → ℕ, Function.Injective p ∧ Function.Injective q ∧
      bordaC p 0 1 = bordaC q 0 1 ∧ scoreC 1 p 0 1 ≠ scoreC 1 q 0 1 := by
  refine ⟨![1, 3, 0, 2], ![0, 3, 1, 2], by decide, by decide, by decide, by decide⟩

/-- **Four candidates**: the Borda ballot is not a function of the score
    ballot. -/
theorem four_borda_not_score :
    ∃ p q : Fin 4 → ℕ, Function.Injective p ∧ Function.Injective q ∧
      scoreC 1 p 0 1 = scoreC 1 q 0 1 ∧ bordaC p 0 1 ≠ bordaC q 0 1 := by
  refine ⟨![0, 3, 1, 2], ![0, 3, 2, 1], by decide, by decide, by decide, by decide⟩

/-! ### Proposition 3 -/

section Prop3

variable {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] {m : ℕ}

/-- The tally of a candidate. -/
def tally (b : V → A ≃ Fin m) (x : A) : ℕ := ∑ i, (b i x : ℕ)

omit [DecidableEq A] [Fintype V] in
lemma sum_ballot (b : A ≃ Fin m) : (∑ x, (b x : ℕ)) * 2 = m * (m - 1) := by
  rw [Equiv.sum_comp b (fun k : Fin m => (k : ℕ)), Fin.sum_univ_eq_sum_range (fun k => k),
    Finset.sum_range_id_mul_two]

/-- **No self-confirming poll.** If every ballot gives a₁ and a₂ the scores
    m − 1 and 0 in some order, a₂ cannot be behind a₁ and ahead of every
    other candidate. -/
theorem no_self_confirming (b : V → A ≃ Fin m) {a1 a2 : A} (h12 : a1 ≠ a2)
    (hm : 3 ≤ Fintype.card A) (hfr : ∀ i, (b i a1 : ℕ) + b i a2 = m - 1) :
    ¬ (tally b a2 < tally b a1 ∧ ∀ x, x ≠ a1 → x ≠ a2 → tally b x < tally b a2) := by
  rintro ⟨h21, hmid⟩
  have hcard : Fintype.card A = m := by
    obtain ⟨i⟩ : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      have e1 : tally b a1 = 0 := by simp [tally, Finset.univ_eq_empty]
      omega
    simpa using Fintype.card_congr (b i)
  set M := univ.filter fun x => x ≠ a1 ∧ x ≠ a2
  have hM : M = (univ.erase a1).erase a2 := by ext x; simp [M, and_comm]
  have hMc : M.card = m - 2 := by
    rw [hM, Finset.card_erase_of_mem (by simp [h12.symm]), Finset.card_erase_of_mem (mem_univ _),
      card_univ, hcard]
    omega
  have hMne : M.Nonempty := by rw [← Finset.card_pos, hMc]; omega
  -- the total
  have htot : (∑ x, tally b x) * 2 = Fintype.card V * (m * (m - 1)) := by
    simp only [tally]
    rw [Finset.sum_comm, Finset.sum_mul]
    simp [sum_ballot]
  have hfr' : tally b a1 + tally b a2 = Fintype.card V * (m - 1) := by
    simp only [tally, ← Finset.sum_add_distrib, hfr]; simp
  have hsplit : ∑ x, tally b x = tally b a1 + tally b a2 + ∑ x ∈ M, tally b x := by
    rw [← Finset.add_sum_erase _ _ (mem_univ a1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h12.symm, mem_univ a2⟩), hM]; ring
  have hlt : ∑ x ∈ M, tally b x < ∑ x ∈ M, tally b a2 :=
    Finset.sum_lt_sum_of_nonempty hMne fun x hx => by
      simp only [M, mem_filter] at hx; exact hmid x hx.2.1 hx.2.2
  rw [Finset.sum_const, smul_eq_mul, hMc] at hlt
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at *
  nlinarith

end Prop3

/-! ### Proposition 4 -/

section Prop4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The voters who rank x above y. -/
def nAbove (p : V → Fin 3 → ℕ) (x y : Fin 3) : ℕ := #{i | p i x < p i y}

/-- The corner Borda tally with three candidates. -/
def tallyC (p : V → Fin 3 → ℕ) (a1 a2 x : Fin 3) : ℕ := ∑ i, bordaC (p i) a1 a2 x

lemma bordaC_front {q : Fin 3 → ℕ} {a1 a2 w l : Fin 3} (h12 : a1 ≠ a2)
    (hw : w = a1 ∧ l = a2 ∨ w = a2 ∧ l = a1) :
    bordaC q a1 a2 w = if q w < q l then 2 else 0 := by
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, bordaC_a1]
  · rw [h1, h2, bordaC_a2 q h12]

/-- **The next poll.** If w beats l by majority, where {w, l} = {a₁, a₂},
    then w gets more corner Borda points than the third candidate x, and x
    more than l. -/
theorem next_poll (p : V → Fin 3 → ℕ) (hs : ∀ i, Function.Injective (p i)) {a1 a2 w l x : Fin 3}
    (h12 : a1 ≠ a2) (hw : w = a1 ∧ l = a2 ∨ w = a2 ∧ l = a1) (hx1 : x ≠ a1) (hx2 : x ≠ a2)
    (hbeat : nAbove p l w < nAbove p w l) :
    tallyC p a1 a2 l < tallyC p a1 a2 x ∧ tallyC p a1 a2 x < tallyC p a1 a2 w := by
  have hl : ∀ i, bordaC (p i) a1 a2 l = if p i l < p i w then 2 else 0 := fun i =>
    bordaC_front h12 (by rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩)
  have hwl : w ≠ l := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12; exact h12.symm]
  have hTw : tallyC p a1 a2 w = 2 * nAbove p w l := by
    simp only [tallyC, bordaC_front h12 hw, nAbove, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have hTl : tallyC p a1 a2 l = 2 * nAbove p l w := by
    simp only [tallyC, hl, nAbove, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have hTx : tallyC p a1 a2 x = Fintype.card V := by
    simp [tallyC, bordaC_third hx1 hx2 h12]
  have hsum : nAbove p w l + nAbove p l w = Fintype.card V := by
    rw [nAbove, nAbove, ← Finset.card_union_of_disjoint]
    · rw [← Finset.card_univ]; congr 1; ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := (hs i).ne hwl
      omega
    · rw [Finset.disjoint_filter]; intro i _ h; omega
  omega

/-- The third candidate. -/
def third (a b : Fin 3) : Fin 3 := ⟨(3 - a.val - b.val) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma third_ne1 : ∀ a b : Fin 3, a ≠ b → third a b ≠ a := by decide
lemma third_ne2 : ∀ a b : Fin 3, a ≠ b → third a b ≠ b := by decide
lemma third_cover : ∀ a b y : Fin 3, a ≠ b → y ≠ a → y ≠ b → y = third a b := by decide

/-- The walk of polls of Proposition 4 on a majority relation `B` without ties:
    the majority winner of the two front-runners leads, the third candidate
    follows. -/
def next (B : Fin 3 → Fin 3 → Bool) (q : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if B q.1 q.2 then (q.1, third q.1 q.2) else (q.2, third q.1 q.2)

/-- A complete and asymmetric majority relation. -/
def Tourn (B : Fin 3 → Fin 3 → Bool) : Prop := ∀ x y, x ≠ y → (B x y = true ↔ B y x = false)

lemma next_lose (B : Fin 3 → Fin 3 → Bool) (q : Fin 3 × Fin 3) (h : B q.1 q.2 = false) :
    (next B q).1 = q.2 := by simp [next, h]

/-- The leader of the next poll beats the other front-runner. -/
lemma next_fst (B : Fin 3 → Fin 3 → Bool) (hB : Tourn B) (q : Fin 3 × Fin 3) (hq : q.1 ≠ q.2) :
    ((next B q).1 = q.1 ∧ B q.1 q.2 = true ∨ (next B q).1 = q.2 ∧ B q.2 q.1 = true) ∧
      (next B q).2 = third q.1 q.2 := by
  unfold next
  by_cases h : B q.1 q.2 = true
  · simp [h]
  · have := (hB q.2 q.1 hq.symm).2 (by simpa using h)
    simp [h, this]

lemma lead_keep (B : Fin 3 → Fin 3 → Bool) (hB : Tourn B) {c : Fin 3}
    (hc : ∀ y, y ≠ c → B c y = true) (q : Fin 3 × Fin 3) (h1 : q.1 = c) (hq : q.1 ≠ q.2) :
    (next B q).1 = c ∧ (next B q).1 ≠ (next B q).2 := by
  have hb : B q.1 q.2 = true := by rw [h1] at hq ⊢; exact hc _ hq.symm
  obtain ⟨-, h2⟩ := next_fst B hB q hq
  have e : (next B q).1 = q.1 := by simp [next, hb]
  refine ⟨e.trans h1, ?_⟩
  rw [e, h2]; exact (third_ne1 _ _ hq).symm

/-- **With a Condorcet winner** c, from any poll of two different candidates c
    leads after two rounds and keeps the lead. -/
theorem walk_condorcet (B : Fin 3 → Fin 3 → Bool) (hB : Tourn B) {c : Fin 3}
    (hc : ∀ y, y ≠ c → B c y = true) (q : Fin 3 × Fin 3) (hq : q.1 ≠ q.2) (n : ℕ) :
    ((next B)^[n + 2] q).1 = c := by
  -- after two rounds c leads
  have h2 : ((next B)^[2] q).1 = c ∧ ((next B)^[2] q).1 ≠ ((next B)^[2] q).2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    obtain ⟨hf, hs⟩ := next_fst B hB q hq
    have hne : (next B q).1 ≠ (next B q).2 := by
      rw [hs]; rcases hf with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact (third_ne1 _ _ hq).symm
      · exact (third_ne2 _ _ hq).symm
    by_cases hc1 : (next B q).1 = c
    · exact lead_keep B hB hc _ hc1 hne
    · -- c is the third candidate and follows
      have hcq : c ≠ q.1 ∧ c ≠ q.2 := by
        constructor <;> intro e <;> rcases hf with ⟨e1, hb⟩ | ⟨e1, hb⟩
        · exact hc1 (e1.trans e.symm)
        · have hcb : B q.1 q.2 = true := by rw [← e]; exact hc q.2 (by rw [e]; exact hq.symm)
          have := (hB q.2 q.1 hq.symm).1 hb; rw [hcb] at this; simp at this
        · have hcb : B q.2 q.1 = true := by rw [← e]; exact hc q.1 (by rw [e]; exact hq)
          have := (hB q.1 q.2 hq).1 hb; rw [hcb] at this; simp at this
        · exact hc1 (e1.trans e.symm)
      have hc2 : (next B q).2 = c := by rw [hs]; exact (third_cover _ _ _ hq hcq.1 hcq.2).symm
      have hbc : B (next B q).1 (next B q).2 = false := by
        rw [hc2]; exact (hB c _ (fun e => hc1 e.symm)).1 (hc _ hc1)
      have e : (next B (next B q)).1 = (next B q).2 := next_lose B _ hbc
      refine ⟨e.trans hc2, ?_⟩
      rw [e, (next_fst B hB _ hne).2]
      exact (third_ne2 _ _ hne).symm
  induction n with
  | zero => exact h2.1
  | succ n ih =>
    have : ∀ n, ((next B)^[n + 2] q).1 = c ∧ ((next B)^[n + 2] q).1 ≠ ((next B)^[n + 2] q).2 := by
      intro n
      induction n with
      | zero => exact h2
      | succ n ihn =>
        rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply']
        exact lead_keep B hB hc _ ihn.1 ihn.2
    exact (this (n + 1)).1

/-- **Without a Condorcet winner** the leader changes at every round after the
    first, to a candidate that beats it. -/
theorem walk_cycle (B : Fin 3 → Fin 3 → Bool) (hB : Tourn B)
    (hnc : ∀ c : Fin 3, ∃ y, y ≠ c ∧ B c y = false) (q : Fin 3 × Fin 3) (hq : q.1 ≠ q.2) :
    (next B (next B q)).1 ≠ (next B q).1 ∧ B (next B (next B q)).1 (next B q).1 = true := by
  obtain ⟨hf, hs⟩ := next_fst B hB q hq
  set w := (next B q).1
  set x := (next B q).2
  -- the leader w beats the other front-runner l
  obtain ⟨l, hl, hwl, hwq⟩ : ∃ l, l ≠ w ∧ B w l = true ∧ (l = q.1 ∨ l = q.2) := by
    rcases hf with ⟨e, hb⟩ | ⟨e, hb⟩
    · exact ⟨q.2, by rw [e]; exact hq.symm, by rw [e]; exact hb, Or.inr rfl⟩
    · exact ⟨q.1, by rw [e]; exact hq, by rw [e]; exact hb, Or.inl rfl⟩
  have hwx : w ≠ x := by
    rw [hs]; rcases hf with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (third_ne1 _ _ hq).symm
    · exact (third_ne2 _ _ hq).symm
  -- so w does not beat x
  obtain ⟨y, hyw, hy⟩ := hnc w
  have hyx : y = x := by
    have hwq' : w = q.1 ∨ w = q.2 := by rcases hf with ⟨e, -⟩ | ⟨e, -⟩ <;> [left; right] <;> exact e
    by_contra hyx
    have hyl : y ≠ l := fun e => by rw [e, hwl] at hy; simp at hy
    rw [hs] at hyx
    have := third_cover _ _ y hq
    rcases hwq with e1 | e1 <;> rcases hwq' with e2 | e2
    · exact hyl (by rw [e1, ← e2] at hl; exact absurd rfl hl)
    · exact hyx (this (by rw [← e1]; exact hyl) (by rw [← e2]; exact hyw))
    · exact hyx (this (by rw [← e2]; exact hyw) (by rw [← e1]; exact hyl))
    · exact hyl (by rw [e1, ← e2] at hl; exact absurd rfl hl)
  rw [hyx] at hy
  have hxw : B x w = true := (hB x w hwx.symm).2 hy
  have e : (next B (next B q)).1 = x := next_lose B _ hy
  rw [e]
  exact ⟨hwx.symm, hxw⟩

end Prop4

/-! ### Proposition 2, the counts -/

section Counts

variable {V : Type*} [Fintype V]

lemma sum_two (P : V → Prop) [DecidablePred P] (c : ℕ) :
    ∑ v, (if P v then c else 0) = c * #{v | P v} := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

/-- **The Borda totals** with three candidates: 2N(a₁ > a₂), 2N(a₂ > a₁), and N for the third. -/
theorem borda_totals (p : V → Fin 3 → ℕ) {a1 a2 x : Fin 3} (h12 : a1 ≠ a2) (hx1 : x ≠ a1)
    (hx2 : x ≠ a2) :
    ∑ v, bordaC (p v) a1 a2 a1 = 2 * #{v | p v a1 < p v a2} ∧
      ∑ v, bordaC (p v) a1 a2 a2 = 2 * #{v | p v a2 < p v a1} ∧
        ∑ v, bordaC (p v) a1 a2 x = Fintype.card V := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bordaC_a1]; exact sum_two _ 2
  · simp only [bordaC_a2 _ h12]; exact sum_two _ 2
  · simp only [bordaC_third hx1 hx2 h12, sum_const, card_univ, smul_eq_mul, mul_one]

/-- The score totals of the front-runners are k times the same two numbers of voters. -/
theorem score_totals (k : ℕ) (p : V → Fin 3 → ℕ) {a1 a2 : Fin 3} (h12 : a1 ≠ a2) :
    ∑ v, scoreC k (p v) a1 a2 a1 = k * #{v | p v a1 < p v a2} ∧
      ∑ v, scoreC k (p v) a1 a2 a2 = k * #{v | p v a2 < p v a1} := by
  constructor
  · simp only [scoreC, ite_true]; exact sum_two _ k
  · simp only [scoreC, h12.symm, ite_false]; exact sum_two _ k

/-- So, for a given number of voters, the Borda count is a function of the score count. -/
theorem borda_count_of_score {k : ℕ} (hk : 0 < k) {a1 a2 : Fin 3} (h12 : a1 ≠ a2) :
    ∃ F : (Fin 3 → ℕ) → Fin 3 → ℕ, ∀ p : V → Fin 3 → ℕ,
      (fun x => ∑ v, bordaC (p v) a1 a2 x) = F fun x => ∑ v, scoreC k (p v) a1 a2 x := by
  refine ⟨fun s x => if x = a1 then 2 * (s a1 / k) else if x = a2 then 2 * (s a2 / k)
    else Fintype.card V, fun p => ?_⟩
  funext x
  obtain ⟨e1, e2⟩ := score_totals k p h12
  simp only [e1, e2, Nat.mul_div_cancel_left _ hk]
  by_cases h1 : x = a1
  · subst h1; simp only [bordaC_a1, ite_true]; exact sum_two _ 2
  · by_cases h2 : x = a2
    · subst h2; simp only [bordaC_a2 _ h12, h1, ite_true, ite_false]; exact sum_two _ 2
    · simp only [(borda_totals p h12 h1 h2).2.2, h1, h2, ite_false]

end Counts

end BordaScore
