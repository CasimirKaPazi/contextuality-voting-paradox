/-
  Seats of groups on a line: *Consent across Levels of Delegation*
  (`notes/consent/consent-across-levels.md`, Section 5b, Proposition 8, item 3).

  Every group has adopted a lottery that its members weakly prefer to the random ballot of the group, and holds a
  seat for each member. A call removes one seat, drawn uniformly. While two or more groups have seats, what is
  agreed is weakly preferred to the call by every member of a group with a seat (`Process`). Outcomes lie on
  a line, losses are proportional to distance, and every peak is an outcome.

  * `step`: if every member of P weakly prefers L to a lottery C between the lowest and the highest peak of P,
    then L lies between these peaks and has the mean of C. The two members at the edges decide this.
  * `state_mean`: at every state the result lies between the peaks of the members of the groups present, and its
    mean is the mean of the groups' means, weighted by their seats.
  * `start_efficient`: an agreement at the start that is efficient gives every participant the value of the mean
    of all peaks, whatever the groups adopted and agreed on later.
-/
module

public import Mathlib
public import Consent.CoreDraw
public import Consent.ConsentLevels

@[expose] public section

open Finset CoreDraw
open ConsentLevels (members)

namespace LineSeats

variable {V G X : Type} [Fintype V] [DecidableEq V] [DecidableEq G] [Fintype X] [DecidableEq X]

/-- The lottery lies between the lowest and the highest peak of the members of P. -/
def Inside (pos : X → ℝ) (ideal : V → X) (P : Finset V) (L : X → ℝ) : Prop :=
  ∀ x, L x ≠ 0 → ∃ a ∈ P, ∃ b ∈ P, pos (ideal a) ≤ pos x ∧ pos x ≤ pos (ideal b)

/-- The utility of participant m. -/
noncomputable def util (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ) (m : V) : X → ℝ :=
  lineUtil (β m) (α m) (pos (ideal m)) pos

variable {pos : X → ℝ} {ideal : V → X} {α β : V → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableEq X] in
/-- **The members at the edges.** -/
theorem step (hα : ∀ m, 0 < α m) {P : Finset V} (hP : P.Nonempty) {C L : X → ℝ}
    (hC1 : ∑ x, C x = 1) (hC : Inside pos ideal P C) (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (h : ∀ m ∈ P, eu C (util pos ideal α β m) ≤ eu L (util pos ideal α β m)) :
    Inside pos ideal P L ∧ eu L pos = eu C pos := by
  obtain ⟨m1, hm1, hmin⟩ := exists_min_image P (fun m => pos (ideal m)) hP
  obtain ⟨m2, hm2, hmax⟩ := exists_max_image P (fun m => pos (ideal m)) hP
  have low : ∀ {Q : X → ℝ}, ∑ x, Q x = 1 → (∀ x, Q x ≠ 0 → pos (ideal m1) ≤ pos x) →
      eu Q (fun x => |pos x - pos (ideal m1)|) = eu Q pos - pos (ideal m1) := fun {Q} h1 hQ => by
    rw [eu_congr_supp Q (f := fun x => |pos x - pos (ideal m1)|)
      (g := fun x => pos x - pos (ideal m1))
      (fun x hx => abs_of_nonneg (sub_nonneg.2 (hQ x hx))), eu_sub_const _ h1]
  have high : ∀ {Q : X → ℝ}, ∑ x, Q x = 1 → (∀ x, Q x ≠ 0 → pos x ≤ pos (ideal m2)) →
      eu Q (fun x => |pos x - pos (ideal m2)|) = pos (ideal m2) - eu Q pos := fun {Q} h1 hQ => by
    rw [eu_congr_supp Q (f := fun x => |pos x - pos (ideal m2)|)
      (g := fun x => pos (ideal m2) - pos x)
      (fun x hx => (abs_of_nonpos (sub_nonpos.2 (hQ x hx))).trans (neg_sub _ _)),
      eu_const_sub _ h1]
  have hCin : ∀ x, C x ≠ 0 → pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2) := fun x hx => by
    obtain ⟨a, ha, b, hb, h1, h2⟩ := hC x hx
    exact ⟨(hmin a ha).trans h1, h2.trans (hmax b hb)⟩
  have hd : ∀ m ∈ P, eu L (fun x => |pos x - pos (ideal m)|) ≤
      eu C (fun x => |pos x - pos (ideal m)|) := fun m hm => by
    have h1 := h m hm
    unfold util at h1
    rw [eu_line _ hL1, eu_line _ hC1] at h1
    exact le_of_mul_le_mul_left (by linarith) (hα m)
  have H1 := hd m1 hm1
  have H2 := hd m2 hm2
  rw [low hC1 fun x hx => (hCin x hx).1] at H1
  rw [high hC1 fun x hx => (hCin x hx).2] at H2
  have hg : ∀ x, 0 ≤ |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
      - (pos (ideal m2) - pos (ideal m1)) := fun x => by
    have a1 := le_abs_self (pos x - pos (ideal m1))
    have a2 := neg_abs_le (pos x - pos (ideal m2))
    linarith
  have hz := eu_eq_zero_of_nonneg L hL0
    (fun x => |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
      - (pos (ideal m2) - pos (ideal m1)))
    hg (by rw [eu_add_sub _ hL1]; linarith)
  have hin : ∀ x, L x ≠ 0 → pos (ideal m1) ≤ pos x ∧ pos x ≤ pos (ideal m2) := fun x hx => by
    have h0 : |pos x - pos (ideal m1)| + |pos x - pos (ideal m2)|
        - (pos (ideal m2) - pos (ideal m1)) = 0 := hz x hx
    constructor
    · linarith [neg_abs_le (pos x - pos (ideal m1)), neg_abs_le (pos x - pos (ideal m2))]
    · linarith [le_abs_self (pos x - pos (ideal m1)), le_abs_self (pos x - pos (ideal m2))]
  rw [low hL1 fun x hx => (hin x hx).1] at H1
  rw [high hL1 fun x hx => (hin x hx).2] at H2
  exact ⟨fun x hx => ⟨m1, hm1, m2, hm2, hin x hx⟩, by linarith⟩

omit [Fintype V] [DecidableEq V] in
/-- Between the peaks of P there is a lottery that gives every member of P the value of the point μ. -/
lemma exists_mix {P : Finset V} {μ : ℝ} {a b : V} (ha : a ∈ P) (hb : b ∈ P)
    (h1 : pos (ideal a) ≤ μ) (h2 : μ ≤ pos (ideal b)) : ∃ M : X → ℝ, (∀ x, 0 ≤ M x) ∧
      ∑ x, M x = 1 ∧ ∀ m ∈ P, eu M (util pos ideal α β m) = β m - α m * |μ - pos (ideal m)| := by
  obtain ⟨lo, hlo, hlomax⟩ := exists_max_image (P.filter fun m => pos (ideal m) ≤ μ)
    (fun m => pos (ideal m)) ⟨a, mem_filter.2 ⟨ha, h1⟩⟩
  obtain ⟨hi, hhi, himin⟩ := exists_min_image (P.filter fun m => μ ≤ pos (ideal m))
    (fun m => pos (ideal m)) ⟨b, mem_filter.2 ⟨hb, h2⟩⟩
  have e1 := (mem_filter.1 hlo).2
  have e2 := (mem_filter.1 hhi).2
  obtain ⟨l, l0, l1, hl⟩ := mix_exists _ _ _ e1 e2
  have hM1 := sum_two (ideal lo) (ideal hi) l
  refine ⟨fun x => (if x = ideal lo then l else 0) + (if x = ideal hi then 1 - l else 0),
    fun x => ?_, hM1, fun m hm => ?_⟩
  · dsimp only
    apply add_nonneg <;> split_ifs <;> linarith
  · unfold util
    rw [eu_line _ hM1, eu_two]
    congr 2
    rcases le_total (pos (ideal m)) μ with hmu | hmu
    · have h3 := hlomax m (mem_filter.2 ⟨hm, hmu⟩)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linear_combination -hl
    · have h3 := himin m (mem_filter.2 ⟨hm, hmu⟩)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linear_combination hl

/-! ### The states -/

variable {g : V → G}

/-- The members of the groups that have a seat in S. -/
def heard (g : V → G) (S : Finset V) : Finset V := univ.filter fun m => ∃ j ∈ S, g j = g m

/-- What the groups adopted, and the results at the states; S is the set of the seats left. -/
structure Process (pos : X → ℝ) (ideal : V → X) (α β : V → ℝ) (g : V → G) (A : G → X → ℝ)
    (R : Finset V → X → ℝ) : Prop where
  adopted0 : ∀ c x, 0 ≤ A c x
  adopted1 : ∀ c, ∑ x, A c x = 1
  result0 : ∀ S x, 0 ≤ R S x
  result1 : ∀ S, ∑ x, R S x = 1
  /-- A group adopts what all its members weakly prefer to its random ballot. -/
  group : ∀ m, avg (members g (g m)) (fun k => util pos ideal α β m (ideal k)) ≤
    eu (A (g m)) (util pos ideal α β m)
  /-- When one group has seats left, its lottery is enacted. -/
  last : ∀ S : Finset V, ∀ i ∈ S, (∀ j ∈ S, g j = g i) → R S = A (g i)
  /-- Otherwise the members of the groups present weakly prefer the result to the call. -/
  agreed : ∀ S : Finset V, ∀ i ∈ S, (∃ j ∈ S, g j ≠ g i) → ∀ m ∈ heard g S,
    eu (callLaw R S) (util pos ideal α β m) ≤ eu (R S) (util pos ideal α β m)

variable {A : G → X → ℝ} {R : Finset V → X → ℝ}

omit [DecidableEq V] [Fintype X] [DecidableEq X] in
lemma heard_mono {S T : Finset V} (h : S ⊆ T) : heard g S ⊆ heard g T := fun m hm => by
  obtain ⟨j, hj, e⟩ := (mem_filter.1 hm).2
  exact mem_filter.2 ⟨mem_univ m, j, h hj, e⟩

/-- The mean of the peaks of the group of j. -/
noncomputable def groupMean (pos : X → ℝ) (ideal : V → X) (g : V → G) (j : V) : ℝ :=
  avg (members g (g j)) fun k => pos (ideal k)

omit [Fintype V] [DecidableEq V] [DecidableEq X] in
/-- An average of lotteries is a lottery, with the average of the means. -/
lemma avg_law {S : Finset V} (hS : S.Nonempty) {Q : V → X → ℝ} (h1 : ∀ k ∈ S, ∑ x, Q k x = 1) :
    ∑ x, avg S (fun k => Q k x) = 1 := by
  unfold avg
  rw [← mul_sum, sum_comm, sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast hS.card_pos.ne')

omit [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] in
lemma avg_supp {S : Finset V} {Q : V → X → ℝ} {x : X} (h : avg S (fun k => Q k x) ≠ 0) :
    ∃ k ∈ S, Q k x ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (by unfold avg; rw [sum_eq_zero hn, mul_zero])

omit [DecidableEq X] in
/-- What the call leads to. -/
lemma call_mean {S : Finset V} (h2 : 2 ≤ S.card) (hR1 : ∀ S, ∑ x, R S x = 1)
    (h : ∀ k ∈ S, Inside pos ideal (heard g (S.erase k)) (R (S.erase k)) ∧
      eu (R (S.erase k)) pos = avg (S.erase k) (groupMean pos ideal g)) :
    ∑ x, callLaw R S x = 1 ∧ Inside pos ideal (heard g S) (callLaw R S) ∧
      eu (callLaw R S) pos = avg S (groupMean pos ideal g) := by
  have hS : S.Nonempty := card_pos.1 (by omega)
  refine ⟨avg_law hS fun k _ => hR1 _, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, hx'⟩ := avg_supp (Q := fun k => R (S.erase k)) hx
    obtain ⟨a, ha, b, hb, hab⟩ := (h k hk).1 x hx'
    exact ⟨a, heard_mono (erase_subset k S) ha, b, heard_mono (erase_subset k S) hb, hab⟩
  · unfold callLaw
    rw [eu_avg, avg_congr S fun k hk => (h k hk).2, avg_erase S _ h2]

/-- **At every state** the result lies between the peaks of the members of the groups present, and has the mean of
the groups' means weighted by their seats. -/
theorem state_mean (hα : ∀ m, 0 < α m) (hR : Process pos ideal α β g A R) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → S.Nonempty →
      Inside pos ideal (heard g S) (R S) ∧ eu (R S) pos = avg S (groupMean pos ideal g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hcard hS
  obtain ⟨i, hi⟩ := hS
  have hheard : (heard g S).Nonempty := ⟨i, mem_filter.2 ⟨mem_univ i, i, hi, rfl⟩⟩
  by_cases hone : ∀ j ∈ S, g j = g i
  · -- one group has seats
    have hm : (members g (g i)).Nonempty := ⟨i, by simp [members]⟩
    have eh : heard g S = members g (g i) := by
      ext m
      simp only [heard, members, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j, hj, e⟩ => e.symm.trans (hone j hj), fun e => ⟨i, hi, e.symm⟩⟩
    -- the random ballot of the group
    let Q : V → X → ℝ := fun k x => if x = ideal k then 1 else 0
    let C : X → ℝ := fun x => avg (members g (g i)) fun k => Q k x
    have hQ : ∀ k (u : X → ℝ), eu (Q k) u = u (ideal k) := fun k u => by
      simp [eu, Q]
    have hC : ∀ u : X → ℝ, eu C u = avg (members g (g i)) fun k => u (ideal k) := fun u => by
      change eu (fun x => avg (members g (g i)) fun k => Q k x) u = _
      rw [eu_avg]
      exact avg_congr _ fun k _ => hQ k u
    rw [hR.last S i hi hone, eh]
    obtain ⟨h1, h2⟩ := step (α := α) (β := β) hα hm (C := C) (L := A (g i))
      (avg_law hm fun k _ => by simp [Q])
      (fun x hx => by
        obtain ⟨k, hk, hx'⟩ := avg_supp hx
        have : x = ideal k := by by_contra hne; exact hx' (ite_eq_right hne)
        exact ⟨k, hk, k, hk, by rw [this], by rw [this]⟩)
      (hR.adopted0 _) (hR.adopted1 _) (fun m hm' => by
        have e : g m = g i := by simpa [members] using hm'
        rw [hC, ← e]; exact hR.group m)
    refine ⟨h1, ?_⟩
    rw [h2, hC, avg_congr S (g := fun _ => groupMean pos ideal g i) fun j hj => by
      unfold groupMean; rw [hone j hj]]
    unfold avg
    rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast (card_pos.2 ⟨i, hi⟩).ne')]
    rfl
  · push Not at hone
    obtain ⟨j, hj, hji⟩ := hone
    have h2 : 2 ≤ S.card := one_lt_card.2 ⟨j, hj, i, hi, fun e => hji (by rw [e])⟩
    obtain ⟨c1, c2, c3⟩ := call_mean (g := g) (pos := pos) (ideal := ideal) h2 hR.result1
      fun k hk => ih _ (by rw [← hcard]; exact card_erase_lt_of_mem hk) _ rfl
        (card_pos.1 (by rw [card_erase_of_mem hk]; omega))
    obtain ⟨h3, h4⟩ := step hα hheard c1 c2 (hR.result0 S) (hR.result1 S)
      (hR.agreed S i hi ⟨j, hj, hji⟩)
    exact ⟨h3, h4.trans c3⟩

omit [DecidableEq V] [Fintype X] [DecidableEq X] in
/-- The groups' means weighted by their members give the mean of all peaks. -/
lemma mean_groups : avg univ (groupMean pos ideal g) = avg univ fun k => pos (ideal k) := by
  unfold avg
  congr 1
  have hne : ∀ j : V, ((members g (g j)).card : ℝ) ≠ 0 := fun j => by
    exact_mod_cast (card_pos.2 ⟨j, by simp [members]⟩).ne'
  calc ∑ j, groupMean pos ideal g j
      = ∑ j, ∑ k, if g k = g j then ((members g (g k)).card : ℝ)⁻¹ * pos (ideal k) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        unfold groupMean avg
        rw [mul_sum, members, sum_filter]
        refine sum_congr rfl fun k _ => ?_
        split_ifs with h
        · rw [h]; rfl
        · rfl
    _ = ∑ k, ∑ j, if g j = g k then ((members g (g k)).card : ℝ)⁻¹ * pos (ideal k) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => if_congr eq_comm rfl rfl
    _ = ∑ k, pos (ideal k) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
        exact (congrArg (· * _) (mul_inv_cancel₀ (hne k))).trans (one_mul _)

/-- **Proposition 8, item 3.** An agreement L at the start that every participant weakly prefers to the call, and
that no other such lottery improves for all, gives every participant the value of the mean of all peaks. -/
theorem start_efficient (hα : ∀ m, 0 < α m) (hR : Process pos ideal α β g A R)
    (h2 : 2 ≤ Fintype.card V) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hLir : ∀ m, eu (callLaw R univ) (util pos ideal α β m) ≤ eu L (util pos ideal α β m))
    (heff : ∀ L' : X → ℝ, (∀ x, 0 ≤ L' x) → ∑ x, L' x = 1 →
      (∀ m, eu L (util pos ideal α β m) ≤ eu L' (util pos ideal α β m)) →
      ∀ m, eu L' (util pos ideal α β m) ≤ eu L (util pos ideal α β m)) (m : V) :
    eu L (util pos ideal α β m) =
      β m - α m * |avg univ (fun k => pos (ideal k)) - pos (ideal m)| := by
  have hne : (univ : Finset V).Nonempty := ⟨m, mem_univ m⟩
  have hall : heard g univ = univ := by ext i; simp [heard]
  obtain ⟨c1, c2, c3⟩ := call_mean (S := univ) (g := g) (pos := pos) (ideal := ideal)
    (by rwa [card_univ]) hR.result1 fun k _ => state_mean hα hR _ _ rfl
      (card_pos.1 (by rw [card_erase_of_mem (mem_univ k), card_univ]; omega))
  rw [hall] at c2
  obtain ⟨-, h3⟩ := step hα hne c1 c2 hL0 hL1 fun m _ => hLir m
  rw [c3, mean_groups] at h3
  set μ := avg univ fun k => pos (ideal k) with hμ
  have upper : ∀ i, eu L (util pos ideal α β i) ≤ β i - α i * |μ - pos (ideal i)| := fun i => by
    have hj := jensen_abs L hL0 hL1 pos (pos (ideal i))
    rw [h3] at hj
    unfold util
    rw [eu_line _ hL1]
    have := mul_le_mul_of_nonneg_left hj (hα i).le
    linarith
  obtain ⟨a, -, ha⟩ := exists_min_image univ (fun k => pos (ideal k)) hne
  obtain ⟨b, -, hb⟩ := exists_max_image univ (fun k => pos (ideal k)) hne
  obtain ⟨M, M0, M1, hM⟩ := exists_mix (α := α) (β := β) (pos := pos) (ideal := ideal)
    (mem_univ a) (mem_univ b) (avg_ge_min univ hne (fun k => pos (ideal k)) a ha)
    (avg_le_max univ hne (fun k => pos (ideal k)) b hb)
  have h4 := heff M M0 M1 (fun i => by rw [hM i (mem_univ i)]; exact upper i) m
  rw [hM m (mem_univ m)] at h4
  exact le_antisymm (upper m) h4

end LineSeats
