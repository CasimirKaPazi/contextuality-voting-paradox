/-
  *The Maximal Lottery as a Model of a Loop* (`notes/loops/maximal-lottery-as-model.md`).

  Setting. A finite set C of candidates and a skew-symmetric matrix of margins M over ℝ,
  `M y x` the margin of y over x (`ClonesMaximal.Skew`). The share of voters who prefer y to
  x is s(y ≻ x) = (1 + M y x)/2 (`share`); for a profile of rankings with n voters and
  M = margin / n this is the share of voters who prefer y to x (`share_profile`, with the
  margins `mg` of `StrategyLottery.lean`). A lottery p is maximal when
  `ClonesMaximal.IsMaxL M p`, that is, Σ_a p_a M a b ≥ 0 for every b, which is (Mp)_b ≤ 0
  with (Mp)_y = Σ_x M y x p_x (`adv`). The channel of p (`chan`) sends x to y ≠ x with
  probability p_y s(y ≻ x); the rest stays at x. `push p K` is the lottery p carried along K.

  * `chan_sum`, `chan_nonneg`: the channel is a channel (rows add up to one, and for a
    lottery and margins between −1 and 1 its entries are not negative).
  * `cross`: for any two vectors p and q,
    (p G_q)_y + (q G_p)_y = p_y + q_y + q_y (Mp)_y + p_y (Mq)_y.
  * `prop1_step`, `prop1`, `prop1_support`: **Proposition 1**. (p G_p)_y − p_y = p_y (Mp)_y;
    p is left in place by its own channel exactly when p_y (Mp)_y = 0 for every y, exactly
    when p is a maximal lottery of the candidates in its support (margins and lottery
    restricted to the finite set of candidates with p_y > 0).
  * `as_model`: a lottery left in place by its own channel is left in place by the product
    of any number of copies of the channel, the hypothesis of `LoopModels.closes_iff`.
  * `prop2`, `prop2_sure_fixed`, `prop2_sure`: **Proposition 2**. p is maximal exactly when
    it is a lottery left in place by its own channel and no candidate outside its support has
    (Mp)_y > 0; a sure candidate is left in place by its own channel, and is maximal exactly
    when no candidate beats it.
  * `circ_div`, `prop3_circulation`: **Proposition 3 (1)**, the first statement. For the
    current c(x → y) = p_x p_y max(M y x, 0), what comes in at y less what goes out is
    p_y (Mp)_y; so the current is a circulation when p is left in place.
  * `around`, `exists_cycle`, `circulation_cycles`, `prop3_cycles`: **Proposition 3 (1)**, the
    second statement. A cycle is a list of distinct candidates, at least two, run by
    `List.formPerm` (each to the next, the last to the first); `around l` is one on each of its
    steps. A function f ≥ 0 on ordered pairs, zero on the diagonal, with inflow equal to outflow
    at every candidate, carries a cycle every step of which has positive weight if it is not
    zero (`exists_cycle`: follow a step with weight out of each candidate until one repeats);
    taking off the least weight on that cycle leaves such a function with fewer pairs of
    positive weight, and induction on their number gives f as a sum of positive multiples of
    `around l` over cycles each step of which carries weight (`circulation_cycles`). For the
    current at rest of a lottery (p ≥ 0) every step x → y of each cycle is a majority within
    the support, x and y in it and y beating x (`prop3_cycles`). (2) and (3) are proved
    without the decomposition.
  * `cut`, `cut_terms`: summing p_b (Mp)_b over the candidates outside a set A gives
    Σ_{b ∉ A, a ∈ A} p_b p_a M b a; at rest, if all these terms are at most zero, all are zero.
  * `prop3_split`: **Proposition 3 (3)**, the step. At rest the support does not fall into
    two non-empty parts A and B with every candidate of A beating every candidate of B. The
    hypothesis that no margin in the support is zero is not needed for this form.
  * `prop3_cycle`: **Proposition 3 (2)**. If p is a lottery at rest, x and y are in the
    support and y beats x, there is a chain of majorities within the support from y back to
    x (`Up p M u v`: u and v in the support, v beats u), so the step x → y lies on a majority
    cycle within the support, which `prop3_cycle'` gives as a closed chain through x. A
    shortest such chain is a simple cycle; that is not formalised. No hypothesis on zero
    margins is needed.
  * `prop3_connected`, `prop3_not_top`, `prop3_not_bottom`: **Proposition 3 (3)**. With no
    zero margin within the support, every candidate of the support reaches every other by a
    chain of majorities within it, and if the support has more than one candidate, every
    candidate of it beats some candidate of it and is beaten by some candidate of it.
  * `prop3_three`: **Proposition 3 (4)**. For the cycle of three with margins α, β, γ > 0
    (`M3`), (β, γ, α)/(α + β + γ) is a maximal lottery, the three currents are equal to
    αβγ/(α + β + γ)², and it is the only lottery with positive entries under which the three
    currents are equal (`prop3_three_unique`).
  * `prop3_stay`: **Proposition 3 (5)**. For every p with Σ p = 1 the holder stays with
    probability (1 + Σ p_x²)/2.
  * `prop4`, `prop4_rest`: **Proposition 4**. With circ(x, y, z) = M x y + M y z + M z x and
    Σ p = 1, Σ_z p_x p_y p_z circ(x, y, z) = p_x p_y (M x y + (Mp)_y − (Mp)_x); so where (Mp)
    vanishes at x and y, p_x p_y M x y is the sum over z of p_x p_y p_z circ(x, y, z).
  * `prop5`: **Proposition 5**. For maximal lotteries p and q, pᵀMq = 0 and (Mp)_y = 0 for
    every y in the support of q.
  * `prop6_div`, `prop6_mix`, `prop6_div_N`, `prop6_cross`: **Proposition 6**. The cross
    current J(x, y) = (p_x q_y + q_x p_y) M y x has divergence q_y (Mp)_y + p_y (Mq)_y, which
    is zero for maximal p and q; the net current N_r(x, y) = r_x r_y M y x of
    r = t p + (1 − t) q is t² N_p + (1 − t)² N_q + t (1 − t) J, with N_p and N_q of zero
    divergence; and p G_q + q G_p = p + q.
  * `cpart_circ`, `prop7a`, `prop7b`, `prop7c`, `prop7d`, `prop7e`: **Proposition 7**. For
    Σ p = 1, g = Mp and c(x, y) = M x y − g x + g y, which is Σ_z p_z circ(x, y, z): c is
    skew-symmetric with Σ_y c(x, y) p_y = 0; a decomposition M x y = h x − h y + c'(x, y) with
    Σ_y c'(x, y) p_y = 0 has h − g constant and c' = c; the game of c is harmonic weighted by
    p; p is maximal exactly when p ≥ 0 and g ≤ 0, and then M = c on the support; for the
    uniform lottery g and c are `GameParts.borda` and `GameParts.cyc`.
  * `prop6_triples`: **Proposition 6 (4)**, for maximal p, q, r the cross flow is
    Σ_z (p_x q_y + q_x p_y) r_z circ(x, y, z). `prop7_channel_c`, `prop7_channel_g`:
    **Proposition 7 (4)**, the channel played with c leaves p in place, played with the
    differences of g it moves p by p_y g_y. `prop7f`: **Proposition 7 (6)**, the part used
    there: some score from a lottery is at least zero. The statement on what playing p secures
    is not here beyond this. Proposition 7 (3): the weighted harmonic condition
    (`prop7c`), and the first part as a game with the potential g_p(x) + g_p(y), with the
    division of M into the three parts (`prop7_potential`; arithmetic once g_p is defined).
  * Orientation: `N` and `J` are taken with `M y x` (the flow from x to y, y beating x); the
    note's N_p(x, y) and J_pq(x, y) are taken with M_xy, so they are `N M p y x`, `J M p q y x`.
  * `example4`: the cycle of four a, b, c, d with margins 1 and zero margins between a, c and
    between b, d: p = (1/2, 0, 1/2, 0) and q = (0, 1/2, 0, 1/2) are maximal, N_p = N_q = 0,
    and J(x, y) = M y x / 4, so 1/4 on each step b → a → d → c → b of the cycle.

  The dimension of the space of circulations and the example of five candidates (Section 3) are in
  `CirculationSpace.lean`. Not here: everything that Section 4 of the note lists as not shown.
-/

module

public import Mathlib
public import Alignment.StrategyLottery
public import Loops.LoopModels
public import Alignment.GameParts

@[expose] public section

open Finset ClonesMaximal

namespace LotteryChannel

variable {C : Type*} [Fintype C] [DecidableEq C]

/-! ### Shares, the channel of a lottery -/

/-- The share of voters who prefer y to x, from the margin of y over x. -/
noncomputable def share (M : C → C → ℝ) (y x : C) : ℝ := (1 + M y x) / 2

/-- (Mp)_y, the margin of y against the lottery p. -/
noncomputable def adv (M : C → C → ℝ) (p : C → ℝ) (y : C) : ℝ := ∑ x, M y x * p x

/-- The channel of p: from x to y ≠ x with probability p_y s(y ≻ x); the rest stays. -/
noncomputable def chan (M : C → C → ℝ) (p : C → ℝ) (x y : C) : ℝ :=
  if y = x then 1 - ∑ z ∈ univ.erase x, p z * share M z x else p y * share M y x

/-- The lottery p carried along the channel K. -/
noncomputable def push (p : C → ℝ) (K : C → C → ℝ) (y : C) : ℝ := ∑ x, p x * K x y

/-- A lottery. -/
def IsLot (p : C → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

omit [Fintype C] [DecidableEq C] in
lemma diag_zero {M : C → C → ℝ} (hM : Skew M) (x : C) : M x x = 0 := by
  have := hM x x; linarith

omit [Fintype C] [DecidableEq C] in
lemma share_sub {M : C → C → ℝ} (hM : Skew M) (y x : C) :
    share M y x - share M x y = M y x := by
  unfold share; rw [hM x y]; ring

omit [Fintype C] [DecidableEq C] in
lemma share_add {M : C → C → ℝ} (hM : Skew M) (y x : C) :
    share M y x + share M x y = 1 := by
  unfold share; rw [hM x y]; ring

omit [DecidableEq C] in
lemma adv_eq {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) (y : C) :
    adv M p y = -∑ a, p a * M a y := by
  unfold adv; rw [← Finset.sum_neg_distrib]
  exact sum_congr rfl fun a _ => by rw [hM a y]; ring

omit [Fintype C] [DecidableEq C] in
/-- For a profile of rankings with n > 0 voters, the share from M = margin / n is the share
    of voters who prefer y to x. -/
lemma share_profile {V : Type*} [Fintype V] {r : V → C → ℕ} (hr : ∀ v, Function.Injective (r v))
    (hn : 0 < Fintype.card V) {x y : C} (h : y ≠ x) :
    share (fun a b => (StrategyLottery.mg r a b : ℝ) / Fintype.card V) y x =
      ((univ.filter fun v => r v y < r v x).card : ℝ) / Fintype.card V := by
  rw [StrategyLottery.count hr h]
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold share; field_simp

lemma chan_eq (M : C → C → ℝ) (p : C → ℝ) (x y : C) :
    chan M p x y = p y * share M y x + if x = y then 1 - ∑ z, p z * share M z y else 0 := by
  unfold chan
  by_cases h : x = y
  · subst h
    rw [Finset.sum_erase_eq_sub (mem_univ x)]; simp only [↓reduceIte]; ring
  · simp [h, Ne.symm h]

lemma chan_sum (M : C → C → ℝ) (p : C → ℝ) (x : C) : ∑ y, chan M p x y = 1 := by
  have h : ∀ y ∈ univ.erase x, chan M p x y = p y * share M y x := fun y hy => by
    simp [chan, Finset.ne_of_mem_erase hy]
  rw [← Finset.add_sum_erase _ _ (mem_univ x), Finset.sum_congr rfl h]
  simp [chan]

lemma chan_nonneg {M : C → C → ℝ} (hb : ∀ a b, -1 ≤ M a b ∧ M a b ≤ 1) {p : C → ℝ}
    (hp : IsLot p) (x y : C) : 0 ≤ chan M p x y := by
  have s0 : ∀ a b, 0 ≤ share M a b := fun a b => by unfold share; linarith [(hb a b).1]
  have s1 : ∀ a b, share M a b ≤ 1 := fun a b => by unfold share; linarith [(hb a b).2]
  unfold chan
  split_ifs
  · have : ∑ z ∈ univ.erase x, p z * share M z x ≤ ∑ z, p z :=
      (Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hp.1 z) (s1 z x)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun z _ _ => hp.1 z)
    linarith [hp.2]
  · exact mul_nonneg (hp.1 y) (s0 y x)

lemma push_chan (M : C → C → ℝ) (p q : C → ℝ) (y : C) :
    push p (chan M q) y = q y * ∑ x, p x * share M y x + p y * (1 - ∑ z, q z * share M z y) := by
  unfold push
  simp only [chan_eq, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-- (p G_q)_y + (q G_p)_y = p_y + q_y + q_y (Mp)_y + p_y (Mq)_y. -/
theorem cross {M : C → C → ℝ} (hM : Skew M) (p q : C → ℝ) (y : C) :
    push p (chan M q) y + push q (chan M p) y =
      p y + q y + (q y * adv M p y + p y * adv M q y) := by
  rw [push_chan, push_chan]
  have e1 : adv M p y = ∑ x, p x * share M y x - ∑ z, p z * share M z y := by
    rw [← Finset.sum_sub_distrib]; unfold adv
    exact sum_congr rfl fun x _ => by rw [← share_sub hM y x]; ring
  have e2 : adv M q y = ∑ x, q x * share M y x - ∑ z, q z * share M z y := by
    rw [← Finset.sum_sub_distrib]; unfold adv
    exact sum_congr rfl fun x _ => by rw [← share_sub hM y x]; ring
  rw [e1, e2]; ring

/-! ### Propositions 1 and 2 -/

/-- **Proposition 1, the identity.** (p G_p)_y − p_y = p_y (Mp)_y. -/
theorem prop1_step {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) (y : C) :
    push p (chan M p) y - p y = p y * adv M p y := by
  have := cross hM p p y; linarith

/-- p is left in place by its own channel exactly when p_y (Mp)_y = 0 for every y. -/
theorem prop1 {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) :
    (∀ y, push p (chan M p) y = p y) ↔ ∀ y, p y * adv M p y = 0 :=
  forall_congr' fun y => by rw [← prop1_step hM p y, sub_eq_zero]

/-- The support of p. -/
noncomputable def supp (p : C → ℝ) : Finset C := univ.filter fun y => 0 < p y

omit [DecidableEq C] in
lemma sum_supp {p : C → ℝ} (hp : ∀ x, 0 ≤ p x) (f : C → ℝ) :
    ∑ a : supp p, p a * f a = ∑ a, p a * f a := by
  rw [Finset.sum_coe_sort (supp p) (fun a => p a * f a), supp, Finset.sum_filter]
  exact sum_congr rfl fun a _ => by
    split_ifs with h
    · rfl
    · rw [le_antisymm (not_lt.mp h) (hp a), zero_mul]

omit [DecidableEq C] in
/-- **Proposition 1, the second equivalence.** For a lottery p, p_y (Mp)_y = 0 for every y
    exactly when p, restricted to its support, is a maximal lottery of the margins restricted
    to its support. -/
theorem prop1_support {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : IsLot p) :
    (∀ y, p y * adv M p y = 0) ↔
      IsMaxL (fun a b : supp p => M a b) (fun a : supp p => p a) := by
  constructor
  · intro h
    refine ⟨fun a => hp.1 a, ?_, fun b => ?_⟩
    · have := sum_supp hp.1 (fun _ => 1); simp only [mul_one] at this; rw [this, hp.2]
    · have hb : 0 < p b := (Finset.mem_filter.mp b.2).2
      have h0 : adv M p b = 0 := (mul_eq_zero.mp (h b)).resolve_left hb.ne'
      rw [sum_supp hp.1 (fun a => M a b)]
      rw [adv_eq hM] at h0; linarith
  · intro h y
    by_cases hy : 0 < p y
    · have hS : Skew fun a b : supp p => M a b := fun a b => hM a b
      have := zero_of_pos hS h (a := ⟨y, Finset.mem_filter.mpr ⟨mem_univ _, hy⟩⟩) hy
      rw [sum_supp hp.1 (fun c => M c y)] at this
      rw [adv_eq hM, this]; simp
    · rw [le_antisymm (not_lt.mp hy) (hp.1 y), zero_mul]

/-- A lottery left in place by its own channel is left in place by the product of any number of
    copies of it: the hypothesis of `LoopModels.closes_iff` for the loop of stages. -/
theorem as_model {M : C → C → ℝ} {p : C → ℝ} (h : ∀ y, push p (chan M p) y = p y) (n : ℕ) :
    Matrix.vecMul p (LoopModels.chain (fun _ => chan M p) n) = p :=
  (LoopModels.lottery_chain (fun _ => chan M p) (fun _ => p) (fun _ y => (h y).symm) n).symm

omit [DecidableEq C] in
/-- For a maximal lottery, (Mp)_y ≤ 0 everywhere. -/
lemma adv_nonpos {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (h : IsMaxL M p) (y : C) :
    adv M p y ≤ 0 := by
  rw [adv_eq hM]; linarith [h.2.2 y]

omit [DecidableEq C] in
lemma adv_zero {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (h : IsMaxL M p) {y : C}
    (hy : 0 < p y) : adv M p y = 0 := by
  rw [adv_eq hM, zero_of_pos hM h hy]; simp

/-- **Proposition 2.** A lottery is maximal exactly when it is left in place by its own
    channel and no candidate outside its support has a positive margin against it. -/
theorem prop2 {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) :
    IsMaxL M p ↔ IsLot p ∧ (∀ y, push p (chan M p) y = p y) ∧
      ∀ y, p y = 0 → adv M p y ≤ 0 := by
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1⟩, (prop1 hM p).mpr fun y => ?_, fun y _ => adv_nonpos hM h y⟩
    rcases (h.1 y).lt_or_eq with hy | hy
    · rw [adv_zero hM h hy, mul_zero]
    · rw [← hy, zero_mul]
  · rintro ⟨hl, hf, ho⟩
    refine ⟨hl.1, hl.2, fun b => ?_⟩
    have : adv M p b ≤ 0 := by
      rcases (hl.1 b).lt_or_eq with hb | hb
      · have := (prop1 hM p).mp hf b
        rw [(mul_eq_zero.mp this).resolve_left hb.ne']
      · exact ho b hb.symm
    rw [adv_eq hM] at this; linarith

/-- A sure candidate is left in place by its own channel. -/
theorem prop2_sure_fixed {M : C → C → ℝ} (hM : Skew M) (x y : C) :
    push ((Pi.single x 1 : C → ℝ)) (chan M ((Pi.single x 1 : C → ℝ))) y = (Pi.single x 1 : C → ℝ) y := by
  have key : ∀ y, (Pi.single x 1 : C → ℝ) y * adv M ((Pi.single x 1 : C → ℝ)) y = 0 :=
    fun y => by
      by_cases h : y = x
      · subst h; simp [adv, Pi.single_apply, diag_zero hM]
      · simp [h]
  exact (prop1 hM ((Pi.single x 1 : C → ℝ))).mpr key y

/-- A sure candidate is a maximal lottery exactly when no candidate beats it. -/
theorem prop2_sure {M : C → C → ℝ} (hM : Skew M) (x : C) :
    IsMaxL M (Pi.single x 1 : C → ℝ) ↔ ∀ y, M y x ≤ 0 := by
  unfold IsMaxL
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
    ite_true]
  constructor
  · rintro ⟨-, -, h⟩ y; have := h y; rw [hM x y] at this; linarith
  · intro h
    refine ⟨fun a => by split_ifs <;> norm_num, by simp, fun b => ?_⟩
    rw [hM x b]; linarith [h b]

/-! ### Proposition 3: what goes around -/

/-- The current from x to y: p_x p_y M y x where y beats x, zero otherwise. -/
noncomputable def current (M : C → C → ℝ) (p : C → ℝ) (x y : C) : ℝ :=
  p x * p y * max (M y x) 0

omit [Fintype C] [DecidableEq C] in
lemma max_sub (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

omit [DecidableEq C] in
/-- What comes in at y less what goes out is p_y (Mp)_y. -/
theorem circ_div {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) (y : C) :
    ∑ x, current M p x y - ∑ z, current M p y z = p y * adv M p y := by
  rw [← Finset.sum_sub_distrib, adv, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by
    unfold current; rw [hM x y]; linear_combination (p x * p y) * max_sub (M y x)

/-- **Proposition 3 (1).** At rest the current is a circulation. -/
theorem prop3_circulation {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ}
    (h : ∀ y, push p (chan M p) y = p y) (y : C) :
    ∑ x, current M p x y = ∑ z, current M p y z := by
  have := circ_div hM p y
  rw [(prop1 hM p).mp h y] at this; linarith

/-- Adding p_b (Mp)_b over the candidates outside A. -/
theorem cut {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) (A : Finset C) :
    ∑ b ∈ Aᶜ, p b * adv M p b = ∑ b ∈ Aᶜ, ∑ a ∈ A, p b * p a * M b a := by
  have split : ∀ b, p b * adv M p b =
      ∑ a ∈ A, p b * p a * M b a + ∑ a ∈ Aᶜ, p b * p a * M b a := fun b => by
    rw [Finset.sum_add_sum_compl, adv, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by ring
  simp only [split, Finset.sum_add_distrib]
  have h0 : ∑ b ∈ Aᶜ, ∑ a ∈ Aᶜ, p b * p a * M b a = 0 := by
    have h : ∑ b ∈ Aᶜ, ∑ a ∈ Aᶜ, p b * p a * M b a =
        -∑ b ∈ Aᶜ, ∑ a ∈ Aᶜ, p b * p a * M b a := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun a _ => by
        rw [← Finset.sum_neg_distrib]
        exact sum_congr rfl fun b _ => by rw [hM b a]; ring
    linarith
  rw [h0, add_zero]

/-- At rest, if every term p_b p_a M b a with a in A and b outside is at most zero, all
    are zero. -/
theorem cut_terms {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ}
    (h : ∀ y, push p (chan M p) y = p y) (A : Finset C)
    (hA : ∀ a ∈ A, ∀ b ∉ A, p b * p a * M b a ≤ 0) :
    ∀ a ∈ A, ∀ b ∉ A, p b * p a * M b a = 0 := by
  have hz := cut hM p A
  have hl : ∑ b ∈ Aᶜ, p b * adv M p b = 0 :=
    Finset.sum_eq_zero fun b _ => (prop1 hM p).mp h b
  rw [hl] at hz
  intro a ha b hb
  have hb' : b ∈ Aᶜ := Finset.mem_compl.mpr hb
  have hin : ∀ b ∈ Aᶜ, ∑ a ∈ A, p b * p a * M b a ≤ 0 := fun b hb =>
    Finset.sum_nonpos fun a ha => hA a ha b (Finset.mem_compl.mp hb)
  have h1 := (Finset.sum_eq_zero_iff_of_nonpos hin).mp hz.symm b hb'
  exact (Finset.sum_eq_zero_iff_of_nonpos fun a ha => hA a ha b hb).mp h1 a ha

/-- **Proposition 3 (3), the step.** At rest the support does not fall into two non-empty
    parts with every candidate of the one part beating every candidate of the other. -/
theorem prop3_split {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ y, push p (chan M p) y = p y) (A : Finset C)
    (hAB : ∀ a ∈ A, ∀ b ∉ A, 0 < p a → 0 < p b → 0 < M a b)
    {a₀ b₀ : C} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∉ A) (pa : 0 < p a₀) (pb : 0 < p b₀) : False := by
  have hA : ∀ a ∈ A, ∀ b ∉ A, p b * p a * M b a ≤ 0 := fun a ha b hb => by
    rcases (hp a).lt_or_eq with h1 | h1
    · rcases (hp b).lt_or_eq with h2 | h2
      · have := hAB a ha b hb h1 h2; rw [hM b a]
        have := mul_pos h2 h1; nlinarith
      · rw [← h2]; simp
    · rw [← h1]; simp
  have := cut_terms hM h A hA a₀ ha₀ b₀ hb₀
  have h3 := hAB a₀ ha₀ b₀ hb₀ pa pb
  rw [hM b₀ a₀] at this
  have := mul_pos pb pa
  nlinarith

/-- A step of a majority within the support: u and v in the support, v beats u. -/
def Up (p : C → ℝ) (M : C → C → ℝ) (u v : C) : Prop := 0 < p u ∧ 0 < p v ∧ 0 < M v u

/-- **Proposition 3 (2).** At rest, if x and y are in the support and y beats x, a chain of
    majorities within the support leads from y back to x. -/
theorem prop3_cycle {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ y, push p (chan M p) y = p y) {x y : C} (px : 0 < p x) (py : 0 < p y)
    (hxy : 0 < M y x) : Relation.ReflTransGen (Up p M) y x := by
  classical
  by_contra hn
  let A : Finset C := univ.filter fun z => Relation.ReflTransGen (Up p M) y z
  have hyA : y ∈ A := Finset.mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have hxA : x ∉ A := fun hx => hn (Finset.mem_filter.mp hx).2
  have hA : ∀ a ∈ A, ∀ b ∉ A, p b * p a * M b a ≤ 0 := fun a ha b hb => by
    by_contra hpos
    push Not at hpos
    have pa : 0 < p a := by
      rcases (hp a).lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1] at hpos; simp at hpos
    have pb : 0 < p b := by
      rcases (hp b).lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1] at hpos; simp at hpos
    have hm : 0 < M b a := by
      by_contra hm; push Not at hm
      have := mul_pos pb pa; nlinarith
    exact hb (Finset.mem_filter.mpr ⟨mem_univ _,
      (Finset.mem_filter.mp ha).2.tail ⟨pa, pb, hm⟩⟩)
  have := cut_terms hM h A hA y hyA x hxA
  rw [hM x y] at this
  have := mul_pos px py
  nlinarith

/-- The step x → y and the chain back give a closed chain of majorities through x. -/
theorem prop3_cycle' {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ y, push p (chan M p) y = p y) {x y : C} (px : 0 < p x) (py : 0 < p y)
    (hxy : 0 < M y x) : Relation.TransGen (Up p M) x x :=
  Relation.TransGen.head' ⟨px, py, hxy⟩ (prop3_cycle hM hp h px py hxy)


/-- The current around the cycle l, one on each step x → (the next of x in l). -/
def around (l : List C) (x y : C) : ℝ := if x ∈ l ∧ l.formPerm x = y then 1 else 0

omit [Fintype C] in
lemma around_nonneg (l : List C) (x y : C) : 0 ≤ around l x y := by
  unfold around; split_ifs <;> norm_num

lemma around_out (l : List C) (y : C) : ∑ z, around l y z = if y ∈ l then 1 else 0 := by
  unfold around
  by_cases hy : y ∈ l
  · simp [hy]
  · simp [hy]

lemma around_in (l : List C) (y : C) : ∑ x, around l x y = if y ∈ l then 1 else 0 := by
  unfold around
  have e : ∀ x, (x ∈ l ∧ l.formPerm x = y) ↔ (x = l.formPerm.symm y ∧ y ∈ l) := fun x => by
    constructor
    · rintro ⟨hx, rfl⟩; exact ⟨by simp, List.formPerm_mem_iff_mem.mpr hx⟩
    · rintro ⟨rfl, hy⟩
      refine ⟨?_, by simp⟩
      rw [← List.formPerm_mem_iff_mem]; simpa using hy
  simp_rw [e]
  by_cases hy : y ∈ l <;> simp [hy]

omit [Fintype C] in
lemma around_diag {l : List C} (hl : l.Nodup) (h2 : 2 ≤ l.length) (x : C) : around l x x = 0 := by
  unfold around
  split_ifs with hh
  · obtain ⟨hx, h⟩ := hh
    exact absurd h ((List.formPerm_apply_mem_ne_self_iff l hl x hx).mpr h2)
  · rfl

/-- A non-zero circulation, not negative and zero on the diagonal, carries a cycle: a list of
    distinct candidates, at least two, with positive weight on each step to the next. -/
theorem exists_cycle {f : C → C → ℝ} (h0 : ∀ x y, 0 ≤ f x y) (hd : ∀ x, f x x = 0)
    (hc : ∀ y, ∑ x, f x y = ∑ z, f y z) {a b : C} (hab : 0 < f a b) :
    ∃ l : List C, l.Nodup ∧ 2 ≤ l.length ∧ ∀ x ∈ l, 0 < f x (l.formPerm x) := by
  classical
  let V : C → Prop := fun x => ∃ z, 0 < f x z
  let s : C → C := fun x => if h : V x then h.choose else x
  have hs : ∀ x, V x → 0 < f x (s x) := fun x hx => by
    simp only [s, hx, ↓reduceDIte]; exact hx.choose_spec
  have hV : ∀ x, V x → V (s x) := fun x hx => by
    have h1 : f x (s x) ≤ ∑ w, f w (s x) :=
      Finset.single_le_sum (fun w _ => h0 w (s x)) (mem_univ x)
    rw [hc] at h1
    by_contra hn
    have : ∀ z, f (s x) z ≤ 0 := fun z => by
      by_contra hz; exact hn ⟨z, not_le.mp hz⟩
    have : ∑ z, f (s x) z ≤ 0 := Finset.sum_nonpos fun z _ => this z
    linarith [hs x hx]
  have hit : ∀ n, V (s^[n] a) := fun n => by
    induction n with
    | zero => exact ⟨b, hab⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact hV _ ih
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => s^[n] a)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set y := s^[i] a with hy
  have hper : Function.IsPeriodicPt s (j - i) y := by
    show s^[j - i] (s^[i] a) = s^[i] a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact he.symm
  have hmem : y ∈ Function.periodicPts s := Function.mk_mem_periodicPts (by omega) hper
  set k := Function.minimalPeriod s y with hk
  have kpos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have hVy : ∀ n, V (s^[n] y) := fun n => by
    rw [hy, ← Function.iterate_add_apply]; exact hit _
  have k1 : k ≠ 1 := by
    intro h1
    have hf : s y = y := (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    have : 0 < f y (s y) := hs y (by simpa using hVy 0)
    rw [hf, hd] at this; exact lt_irrefl _ this
  let l : List C := (List.range k).map fun n => s^[n] y
  have hlen : l.length = k := by simp [l]
  have hnd : l.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro m hm n hn hmn
    exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.mp hm) (List.mem_range.mp hn) hmn
  refine ⟨l, hnd, by omega, ?_⟩
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  have hn' : n < l.length := by rw [hlen]; exact List.mem_range.mp hn
  have hget : l[n] = s^[n] y := by simp [l]
  have := List.formPerm_apply_getElem l hnd n hn'
  rw [hget] at this
  rw [this]
  have hget2 : l[(n + 1) % l.length]'(Nat.mod_lt _ (by omega)) = s (s^[n] y) := by
    simp only [l, List.getElem_map, List.getElem_range]
    rw [hlen, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  rw [hget2]
  exact hs _ (hVy n)

/-- **Decomposition of a circulation into cycles.** A circulation with weights that are not
    negative and zero on the diagonal is a sum, with positive weights, of the currents around
    cycles each of whose steps carries weight. -/
theorem circulation_cycles : ∀ (n : ℕ) (f : C → C → ℝ),
    (univ.filter fun e : C × C => 0 < f e.1 e.2).card = n →
    (∀ x y, 0 ≤ f x y) → (∀ x, f x x = 0) → (∀ y, ∑ x, f x y = ∑ z, f y z) →
    ∃ L : List (List C × ℝ), (∀ c ∈ L, c.1.Nodup ∧ 2 ≤ c.1.length ∧ 0 < c.2 ∧
        ∀ x ∈ c.1, 0 < f x (c.1.formPerm x)) ∧
      ∀ x y, f x y = (L.map fun c => c.2 * around c.1 x y).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn h0 hd hc
  by_cases hz : ∃ a b, 0 < f a b
  swap
  · push Not at hz
    exact ⟨[], by simp, fun x y => by simp; exact le_antisymm (hz x y) (h0 x y)⟩
  obtain ⟨a, b, hab⟩ := hz
  obtain ⟨l, hnd, h2, hpos⟩ := exists_cycle h0 hd hc hab
  have hne : l.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  obtain ⟨x₀, hx₀, hwx₀⟩ := Finset.exists_mem_eq_inf' hne (fun x => f x (l.formPerm x))
  set w := l.toFinset.inf' hne (fun x => f x (l.formPerm x)) with hw
  have wpos : 0 < w := by
    rw [hwx₀]; exact hpos x₀ (List.mem_toFinset.mp hx₀)
  have wle : ∀ x ∈ l, w ≤ f x (l.formPerm x) := fun x hx =>
    Finset.inf'_le _ (List.mem_toFinset.mpr hx)
  let f' : C → C → ℝ := fun x y => f x y - w * around l x y
  have h0' : ∀ x y, 0 ≤ f' x y := fun x y => by
    simp only [f']
    unfold around
    split_ifs with h
    · obtain ⟨hx, rfl⟩ := h; linarith [wle x hx]
    · simp [h0 x y]
  have hd' : ∀ x, f' x x = 0 := fun x => by simp [f', hd, around_diag hnd h2]
  have hc' : ∀ y, ∑ x, f' x y = ∑ z, f' y z := fun y => by
    simp only [f', Finset.sum_sub_distrib, ← Finset.mul_sum, around_in, around_out, hc]
  have hsub : (univ.filter fun e : C × C => 0 < f' e.1 e.2) ⊂
      (univ.filter fun e : C × C => 0 < f e.1 e.2) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(x₀, l.formPerm x₀), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact hpos x₀ (List.mem_toFinset.mp hx₀)
      · simp only [mem_filter, mem_univ, true_and, not_lt, f']
        have : around l x₀ (l.formPerm x₀) = 1 := by
          unfold around; simp [List.mem_toFinset.mp hx₀]
        rw [this, ← hwx₀]; simp
    · intro e he
      simp only [mem_filter, mem_univ, true_and, f'] at he ⊢
      have := around_nonneg l e.1 e.2
      nlinarith
  obtain ⟨L, hL, hsum⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) f' rfl h0' hd' hc'
  refine ⟨(l, w) :: L, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hnd, h2, wpos, hpos⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hL c hc
      refine ⟨a1, a2, a3, fun x hx => ?_⟩
      have := a4 x hx
      simp only [f'] at this
      have := around_nonneg l x (c.1.formPerm x)
      nlinarith
  · intro x y
    simp only [List.map_cons, List.sum_cons, ← hsum x y, f']
    ring

/-- **Proposition 3 (1)**, the second statement. At rest the current is a sum, with positive
    weights, of currents around cycles of distinct candidates, each step x → (the next of x)
    a majority within the support: x and the next in the support, the next beating x. -/
theorem prop3_cycles {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ y, push p (chan M p) y = p y) :
    ∃ L : List (List C × ℝ), (∀ c ∈ L, c.1.Nodup ∧ 2 ≤ c.1.length ∧ 0 < c.2 ∧
        ∀ x ∈ c.1, Up p M x (c.1.formPerm x)) ∧
      ∀ x y, current M p x y = (L.map fun c => c.2 * around c.1 x y).sum := by
  obtain ⟨L, hL, hs⟩ := circulation_cycles _ (current M p) rfl
    (fun x y => mul_nonneg (mul_nonneg (hp x) (hp y)) (le_max_right _ _))
    (fun x => by simp [current, diag_zero hM x]) (prop3_circulation hM h)
  refine ⟨L, fun c hc => ?_, hs⟩
  obtain ⟨a1, a2, a3, a4⟩ := hL c hc
  refine ⟨a1, a2, a3, fun x hx => ?_⟩
  have hpos := a4 x hx
  unfold current at hpos
  set y := c.1.formPerm x
  have hm : 0 < M y x := by
    by_contra hn; push Not at hn
    rw [max_eq_right hn] at hpos; simp at hpos
  have hxy : 0 < p x * p y := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (le_max_right (M y x) 0)
    linarith
  refine ⟨?_, ?_, hm⟩
  · rcases (hp x).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hxy; simp at hxy
  · rcases (hp y).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hxy; simp at hxy

/-- **Proposition 3 (3).** At rest, with no zero margin within the support, every candidate of
    the support reaches every other by a chain of majorities within the support. -/
theorem prop3_connected {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ y, push p (chan M p) y = p y)
    (hz : ∀ a b, 0 < p a → 0 < p b → a ≠ b → M a b ≠ 0)
    {x y : C} (px : 0 < p x) (py : 0 < p y) : Relation.ReflTransGen (Up p M) x y := by
  by_cases e : x = y
  · rw [e]
  rcases lt_or_gt_of_ne (hz y x py px (Ne.symm e)) with h1 | h1
  · have : 0 < M x y := by rw [hM x y]; linarith
    exact prop3_cycle hM hp h py px this
  · exact Relation.ReflTransGen.single ⟨px, py, h1⟩

/-- With no zero margin within the support, no candidate of a support of more than one beats
    all the others in it. -/
theorem prop3_not_top {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ y, push p (chan M p) y = p y)
    (hz : ∀ a b, 0 < p a → 0 < p b → a ≠ b → M a b ≠ 0)
    {x y : C} (px : 0 < p x) (py : 0 < p y) (hxy : x ≠ y) :
    ∃ z, 0 < p z ∧ 0 < M z x := by
  by_contra hn
  push Not at hn
  refine prop3_split hM hp h {x} (fun a ha b hb pa pb => ?_) (mem_singleton_self x)
    (by simpa using Ne.symm hxy) px py
  rw [mem_singleton] at ha; subst ha
  have hb' : b ≠ a := by simpa using hb
  have := hn b pb
  rcases lt_or_gt_of_ne (hz b a pb pa hb') with h1 | h1
  · rw [hM a b]; linarith
  · linarith

/-- … nor loses to all the others in it. -/
theorem prop3_not_bottom {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ y, push p (chan M p) y = p y)
    (hz : ∀ a b, 0 < p a → 0 < p b → a ≠ b → M a b ≠ 0)
    {x y : C} (px : 0 < p x) (py : 0 < p y) (hxy : x ≠ y) :
    ∃ z, 0 < p z ∧ 0 < M x z := by
  by_contra hn
  push Not at hn
  refine prop3_split hM hp h (univ.erase x) (fun a ha b hb pa pb => ?_)
    (mem_erase.mpr ⟨Ne.symm hxy, mem_univ _⟩) (by simp) py px
  have hb' : b = x := by by_contra hb'; exact hb (mem_erase.mpr ⟨hb', mem_univ _⟩)
  subst hb'
  have ha' : a ≠ b := (mem_erase.mp ha).1
  have := hn a pa
  rcases lt_or_gt_of_ne (hz a b pa pb ha') with h1 | h1
  · rw [hM b a] at this; linarith
  · exact h1

/-! ### Proposition 3 (4): the cycle of three -/

/-- a beats b by α, b beats c by β, c beats a by γ. -/
def M3 (α β γ : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, α, -γ], ![-α, 0, β], ![γ, -β, 0]]

/-- (β, γ, α)/(α + β + γ). -/
noncomputable def p3 (α β γ : ℝ) : Fin 3 → ℝ := fun i => ![β, γ, α] i / (α + β + γ)

/-- **Proposition 3 (4).** (β, γ, α)/(α + β + γ) is a maximal lottery, and the three currents
    under it are equal to αβγ/(α + β + γ)². -/
theorem prop3_three {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    IsMaxL (M3 α β γ) (p3 α β γ) ∧
      current (M3 α β γ) (p3 α β γ) 1 0 = α * β * γ / (α + β + γ) ^ 2 ∧
      current (M3 α β γ) (p3 α β γ) 2 1 = α * β * γ / (α + β + γ) ^ 2 ∧
      current (M3 α β γ) (p3 α β γ) 0 2 = α * β * γ / (α + β + γ) ^ 2 := by
  have hS : 0 < α + β + γ := by linarith
  refine ⟨⟨fun i => ?_, ?_, fun b => ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [p3] <;> positivity
  · simp [p3, Fin.sum_univ_three]; field_simp; ring
  · fin_cases b <;> simp [p3, M3, Fin.sum_univ_three] <;> ring_nf <;> simp
  all_goals
    simp [current, p3, M3, max_eq_left hα.le, max_eq_left hβ.le, max_eq_left hγ.le]
    field_simp

/-- … and it is the only lottery with positive entries under which the three currents are
    equal. -/
theorem prop3_three_unique {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (h1 : q 0 * q 1 * α = q 1 * q 2 * β) (h2 : q 1 * q 2 * β = q 2 * q 0 * γ) :
    q = p3 α β γ := by
  have e1 : q 0 * α = q 2 * β := by
    have := hq 1
    have : q 1 * (q 0 * α - q 2 * β) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have e2 : q 1 * β = q 0 * γ := by
    have := hq 2
    have : q 2 * (q 1 * β - q 0 * γ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  rw [Fin.sum_univ_three] at hs
  have hS : 0 < α + β + γ := by linarith
  have h0 : q 0 = β / (α + β + γ) := by
    rw [eq_div_iff hS.ne']
    have : β * (q 0 + q 1 + q 2) = β := by rw [hs, mul_one]
    nlinarith
  funext i
  fin_cases i
  · simp [p3, h0]
  · show q 1 = _
    simp only [p3]
    have : q 1 = q 0 * γ / β := by rw [eq_div_iff hβ.ne']; linarith
    rw [this, h0]; simp; field_simp
  · show q 2 = _
    simp only [p3]
    have : q 2 = q 0 * α / β := by rw [eq_div_iff hβ.ne']; linarith
    rw [this, h0]; simp; field_simp

/-! ### Proposition 3 (5): the holder stays -/

/-- **Proposition 3 (5).** At each step the holder stays with probability (1 + Σ p_x²)/2. -/
theorem prop3_stay {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) :
    ∑ x, p x * chan M p x x = (1 + ∑ x, p x ^ 2) / 2 := by
  have hc : ∀ x, chan M p x x = 1 - ∑ z, p z * share M z x + p x * share M x x := fun x => by
    rw [chan_eq]; simp; ring
  have hxx : ∀ x, share M x x = 1 / 2 := fun x => by simp [share, diag_zero hM]
  set D := ∑ x, ∑ z, p x * (p z * share M z x) with hD
  have hD2 : D + D = 1 := by
    have : D = ∑ x, ∑ z, p x * (p z * share M x z) := by
      rw [hD, Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    nth_rewrite 2 [this]
    rw [hD, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have : ∀ x z, p x * (p z * share M z x) + p x * (p z * share M x z) = p x * p z :=
      fun x z => by linear_combination (p x * p z) * share_add hM z x
    simp_rw [this, ← Finset.mul_sum, hs, mul_one, hs]
  simp_rw [hc, hxx, mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [hs, ← hD]
  have : ∑ x, p x * (p x * (1 / 2)) = (∑ x, p x ^ 2) / 2 := by
    rw [Finset.sum_div]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; linarith

/-! ### Proposition 4: the net flow as a sum of circulations of three -/

/-- The circulation of the margins around x, y, z. -/
def circ (M : C → C → ℝ) (x y z : C) : ℝ := M x y + M y z + M z x

omit [DecidableEq C] in
/-- **Proposition 4.** For Σ p = 1, Σ_z p_x p_y p_z circ(x, y, z)
    = p_x p_y (M x y + (Mp)_y − (Mp)_x). -/
theorem prop4 {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) (x y : C) :
    ∑ z, p x * p y * p z * circ M x y z = p x * p y * (M x y + adv M p y - adv M p x) := by
  have : ∀ z, p x * p y * p z * circ M x y z =
      p x * p y * (M x y * p z + M y z * p z - M x z * p z) := fun z => by
    unfold circ; rw [hM z x]; ring
  simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hs, adv]
  ring

omit [DecidableEq C] in
/-- Where (Mp) vanishes at x and y, the net flow p_x p_y M x y is the sum over z of
    p_x p_y p_z circ(x, y, z). -/
theorem prop4_rest {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) {x y : C}
    (hx : adv M p x = 0) (hy : adv M p y = 0) :
    p x * p y * M x y = ∑ z, p x * p y * p z * circ M x y z := by
  rw [prop4 hM hs, hx, hy]; ring

/-! ### Propositions 5 and 6: several maximal lotteries -/

omit [DecidableEq C] in
/-- **Proposition 5.** For maximal lotteries p and q, pᵀMq = 0, and (Mp)_y = 0 on the support
    of q. -/
theorem prop5 {M : C → C → ℝ} (hM : Skew M) {p q : C → ℝ} (hp : IsMaxL M p) (hq : IsMaxL M q) :
    ∑ x, ∑ y, p x * M x y * q y = 0 ∧ ∀ y, 0 < q y → adv M p y = 0 := by
  have np : ∀ y, adv M p y ≤ 0 := fun y => by rw [adv_eq hM]; linarith [hp.2.2 y]
  have nq : ∀ y, adv M q y ≤ 0 := fun y => by rw [adv_eq hM]; linarith [hq.2.2 y]
  have t1 : ∑ y, q y * adv M p y ≤ 0 := Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hq.1 y) (np y)
  have t2 : ∑ y, p y * adv M q y ≤ 0 := Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 y) (nq y)
  have e : ∑ y, q y * adv M p y = -∑ x, p x * adv M q x := by
    simp only [adv, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun x _ => by
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun y _ => by rw [hM y x]; ring
  have z1 : ∑ y, q y * adv M p y = 0 := by linarith
  have z2 : ∑ x, p x * adv M q x = 0 := by linarith
  refine ⟨?_, fun y hy => ?_⟩
  · rw [← z2]; simp only [adv, Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  · have := (Finset.sum_eq_zero_iff_of_nonpos fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos (hq.1 y) (np y)).mp z1 y (mem_univ _)
    exact (mul_eq_zero.mp this).resolve_left hy.ne'

/-- The cross current of p and q. -/
def J (M : C → C → ℝ) (p q : C → ℝ) (x y : C) : ℝ := (p x * q y + q x * p y) * M y x

/-- The net current of r. -/
def N (M : C → C → ℝ) (r : C → ℝ) (x y : C) : ℝ := r x * r y * M y x

omit [DecidableEq C] in
/-- The divergence of the cross current is q_y (Mp)_y + p_y (Mq)_y. -/
theorem J_div (M : C → C → ℝ) (p q : C → ℝ) (y : C) :
    ∑ x, J M p q x y = q y * adv M p y + p y * adv M q y := by
  simp only [J, adv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq C] in
/-- **Proposition 6.** For maximal p and q the cross current has zero divergence. -/
theorem prop6_div {M : C → C → ℝ} (hM : Skew M) {p q : C → ℝ} (hp : IsMaxL M p)
    (hq : IsMaxL M q) (y : C) : ∑ x, J M p q x y = 0 := by
  rw [J_div]
  have a : q y * adv M p y = 0 := by
    rcases (hq.1 y).lt_or_eq with h | h
    · rw [(prop5 hM hp hq).2 y h, mul_zero]
    · rw [← h, zero_mul]
  have b : p y * adv M q y = 0 := by
    rcases (hp.1 y).lt_or_eq with h | h
    · rw [(prop5 hM hq hp).2 y h, mul_zero]
    · rw [← h, zero_mul]
  rw [a, b, add_zero]

omit [Fintype C] [DecidableEq C] in
/-- The net current of t p + (1 − t) q is t² N_p + (1 − t)² N_q + t (1 − t) J. -/
theorem prop6_mix (M : C → C → ℝ) (p q : C → ℝ) (t : ℝ) (x y : C) :
    N M (fun z => t * p z + (1 - t) * q z) x y =
      t ^ 2 * N M p x y + (1 - t) ^ 2 * N M q x y + t * (1 - t) * J M p q x y := by
  unfold N J; ring

omit [DecidableEq C] in
/-- The net current of a maximal lottery has zero divergence. -/
theorem prop6_div_N {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : IsMaxL M p) (y : C) :
    ∑ x, N M p x y = 0 := by
  have : ∑ x, N M p x y = p y * adv M p y := by
    simp only [N, adv, Finset.mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [this]
  rcases (hp.1 y).lt_or_eq with h | h
  · rw [adv_zero hM hp h, mul_zero]
  · rw [← h, zero_mul]

/-- For maximal p and q, p G_q + q G_p = p + q. -/
theorem prop6_cross {M : C → C → ℝ} (hM : Skew M) {p q : C → ℝ} (hp : IsMaxL M p)
    (hq : IsMaxL M q) (y : C) :
    push p (chan M q) y + push q (chan M p) y = p y + q y := by
  rw [cross hM, ← J_div, prop6_div hM hp hq, add_zero]

/-! ### The example of a cycle of four -/

/-- a beats b beats c beats d beats a by 1; a, c and b, d tie. -/
def M4 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, -1], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![1, 0, -1, 0]]

noncomputable def p4 : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]
noncomputable def q4 : Fin 4 → ℝ := ![0, 1 / 2, 0, 1 / 2]

theorem example4 :
    Skew M4 ∧ IsMaxL M4 p4 ∧ IsMaxL M4 q4 ∧ N M4 p4 = 0 ∧ N M4 q4 = 0 ∧
      J M4 p4 q4 = (fun x y => M4 y x / 4) ∧
      J M4 p4 q4 1 0 = 1 / 4 ∧ J M4 p4 q4 0 3 = 1 / 4 ∧ J M4 p4 q4 3 2 = 1 / 4 ∧
      J M4 p4 q4 2 1 = 1 / 4 := by
  have hJ : J M4 p4 q4 = (fun x y => M4 y x / 4) := by
    funext x y; fin_cases x <;> fin_cases y <;> norm_num [J, M4, p4, q4]
  refine ⟨fun a b => ?_, ⟨fun a => ?_, ?_, fun b => ?_⟩, ⟨fun a => ?_, ?_, fun b => ?_⟩,
    ?_, ?_, hJ, ?_, ?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [M4]
  · fin_cases a <;> norm_num [p4]
  · norm_num [p4, Fin.sum_univ_four]
  · fin_cases b <;> norm_num [M4, p4, Fin.sum_univ_four]
  · fin_cases a <;> norm_num [q4]
  · norm_num [q4, Fin.sum_univ_four]
  · fin_cases b <;> norm_num [M4, q4, Fin.sum_univ_four]
  · funext x y; fin_cases x <;> fin_cases y <;> norm_num [N, M4, p4]
  · funext x y; fin_cases x <;> fin_cases y <;> norm_num [N, M4, q4]
  all_goals (rw [hJ]; norm_num [M4])

/-! ### Proposition 7: the part of the margins that a lottery sees as cyclic -/

/-- c(x, y) = M x y − g x + g y with g = Mp. -/
noncomputable def cpart (M : C → C → ℝ) (p : C → ℝ) (x y : C) : ℝ :=
  M x y - adv M p x + adv M p y

omit [DecidableEq C] in
/-- By Proposition 4, c(x, y) = Σ_z p_z circ(x, y, z). -/
theorem cpart_circ {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) (x y : C) :
    cpart M p x y = ∑ z, p z * circ M x y z := by
  have h := prop4 hM hs x y
  have : ∀ z, p z * circ M x y z = M x y * p z + M y z * p z - M x z * p z := fun z => by
    unfold circ; rw [hM z x]; ring
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  unfold cpart adv; ring

omit [DecidableEq C] in
lemma sum_p_adv {M : C → C → ℝ} (hM : Skew M) (p : C → ℝ) : ∑ y, adv M p y * p y = 0 := by
  have h := inner_zero hM p
  have : ∑ y, adv M p y * p y = -∑ b, p b * ∑ a, p a * M a b := by
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun y _ => by rw [adv_eq hM]; ring
  rw [this, h, neg_zero]

omit [DecidableEq C] in
/-- **Proposition 7 (a).** c is skew-symmetric, and Σ_y c(x, y) p_y = 0 for every x. -/
theorem prop7a {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) :
    Skew (cpart M p) ∧ ∀ x, ∑ y, cpart M p x y * p y = 0 := by
  refine ⟨fun x y => by unfold cpart; rw [hM x y]; ring, fun x => ?_⟩
  have : ∀ y, cpart M p x y * p y = M x y * p y - adv M p x * p y + adv M p y * p y :=
    fun y => by unfold cpart; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
    sum_p_adv hM p]
  unfold adv; ring

omit [DecidableEq C] in
/-- **Proposition 7 (b), uniqueness.** If M x y = h x − h y + c'(x, y) with
    Σ_y c'(x, y) p_y = 0 for every x, then h − g is constant and c' = c. -/
theorem prop7b {M : C → C → ℝ} {p : C → ℝ} (hs : ∑ x, p x = 1) (h : C → ℝ)
    (c' : C → C → ℝ) (hd : ∀ x y, M x y = h x - h y + c' x y)
    (hc : ∀ x, ∑ y, c' x y * p y = 0) :
    (∃ k, ∀ x, h x - adv M p x = k) ∧ c' = cpart M p := by
  have hg : ∀ x, adv M p x = h x - ∑ y, h y * p y := fun x => by
    have : ∀ y, M x y * p y = h x * p y - h y * p y + c' x y * p y := fun y => by
      rw [hd]; ring
    unfold adv
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hc x]
    ring
  refine ⟨⟨∑ y, h y * p y, fun x => by rw [hg]; ring⟩, ?_⟩
  funext x y
  unfold cpart; rw [hg, hg, hd]; ring

omit [DecidableEq C] in
/-- **Proposition 7 (c).** The game in which the first is paid c(i, j) and the second c(j, i)
    is harmonic weighted by p: at every pair the weighted gains of the changes add up to zero. -/
theorem prop7c {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) (i j : C) :
    ∑ k, p k * (cpart M p k j - cpart M p i j) + ∑ l, p l * (cpart M p l i - cpart M p j i) = 0 := by
  obtain ⟨hsk, hrow⟩ := prop7a hM hs
  have e : ∀ x, ∑ k, p k * cpart M p k x = 0 := fun x => by
    have := hrow x
    have : ∑ k, p k * cpart M p k x = -∑ y, cpart M p x y * p y := by
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun k _ => by rw [hsk k x]; ring
    rw [this, hrow x, neg_zero]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, e, hsk j i]
  ring

omit [DecidableEq C] in
/-- **Proposition 7 (d).** For Σ p = 1, p is a maximal lottery exactly when p ≥ 0 and g ≤ 0;
    and then M x y = c(x, y) for x and y in the support. -/
theorem prop7d {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) :
    (IsMaxL M p ↔ (∀ x, 0 ≤ p x) ∧ ∀ y, adv M p y ≤ 0) ∧
      (IsMaxL M p → ∀ x y, 0 < p x → 0 < p y → M x y = cpart M p x y) := by
  refine ⟨⟨fun h => ⟨h.1, adv_nonpos hM h⟩, fun ⟨h0, h1⟩ =>
    ⟨h0, hs, fun b => by have := h1 b; rw [adv_eq hM] at this; linarith⟩⟩, ?_⟩
  intro h x y hx hy
  unfold cpart; rw [adv_zero hM h hx, adv_zero hM h hy]; ring

omit [DecidableEq C] in
/-- **Proposition 7 (e).** For the uniform lottery, g is the mean margin of
    `GameParts.lean` and c its cyclic part. -/
theorem prop7e [Nonempty C] (M : C → C → ℝ) :
    adv M (fun _ => 1 / (Fintype.card C : ℝ)) = GameParts.borda M ∧
      cpart M (fun _ => 1 / (Fintype.card C : ℝ)) = GameParts.cyc M := by
  have hg : adv M (fun _ => 1 / (Fintype.card C : ℝ)) = GameParts.borda M := by
    funext x
    unfold adv GameParts.borda
    rw [Finset.sum_div]
    exact sum_congr rfl fun y _ => by ring
  refine ⟨hg, ?_⟩
  funext x y
  unfold cpart GameParts.cyc; rw [hg]; ring

/-! ### Further statements of Propositions 6 and 7 -/

omit [DecidableEq C] in
/-- **Proposition 6 (4).** For maximal p, q and r, the cross flow is carried by the triples:
    (p_x q_y + q_x p_y) M x y = Σ_z (p_x q_y + q_x p_y) r_z circ(x, y, z). In the orientation
    of `J` the left side is `J M p q y x`. -/
theorem prop6_triples {M : C → C → ℝ} (hM : Skew M) {p q r : C → ℝ} (hp : IsMaxL M p)
    (hq : IsMaxL M q) (hr : IsMaxL M r) (x y : C) :
    J M p q y x = ∑ z, (p x * q y + q x * p y) * r z * circ M x y z := by
  have hc : ∑ z, r z * circ M x y z = M x y + adv M r y - adv M r x := by
    have : ∀ z, r z * circ M x y z = M x y * r z + M y z * r z - M x z * r z := fun z => by
      unfold circ; rw [hM z x]; ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hr.2.1]
    unfold adv; ring
  have e : ∑ z, (p x * q y + q x * p y) * r z * circ M x y z =
      (p x * q y + q x * p y) * (M x y + adv M r y - adv M r x) := by
    rw [← hc, Finset.mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [e]; unfold J
  have z : ∀ a b : C → ℝ, IsMaxL M a → IsMaxL M b → 0 < a x * b y →
      adv M r x = 0 ∧ adv M r y = 0 := fun a b ha hb h => by
    have ax : 0 < a x := by
      rcases (ha.1 x).lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, zero_mul] at h; exact absurd h (lt_irrefl 0)
    have bx : 0 < b y := by
      rcases (hb.1 y).lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, mul_zero] at h; exact absurd h (lt_irrefl 0)
    exact ⟨(prop5 hM hr ha).2 x ax, (prop5 hM hr hb).2 y bx⟩
  have n1 := mul_nonneg (hp.1 x) (hq.1 y)
  have n2 := mul_nonneg (hq.1 x) (hp.1 y)
  rcases n1.lt_or_eq with h1 | h1
  · obtain ⟨a, b⟩ := z p q hp hq h1; rw [a, b]; ring
  rcases n2.lt_or_eq with h2 | h2
  · obtain ⟨a, b⟩ := z q p hq hp h2; rw [a, b]; ring
  linear_combination (adv M r y - adv M r x) * h1 + (adv M r y - adv M r x) * h2

/-- **Proposition 7 (4), first half.** The channel of p played with the part c that goes
    around leaves p in place, for every p with Σ p = 1. -/
theorem prop7_channel_c {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) (y : C) :
    push p (chan (cpart M p) p) y = p y := by
  obtain ⟨hsk, hrow⟩ := prop7a hM hs
  have := prop1_step hsk p y
  have h0 : adv (cpart M p) p y = 0 := by unfold adv; exact hrow y
  rw [h0, mul_zero] at this; linarith

/-- **Proposition 7 (4), second half.** Played with the differences g x − g y alone, the channel
    moves p by p_y g_y at y. -/
theorem prop7_channel_g {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hs : ∑ x, p x = 1) (y : C) :
    push p (chan (fun a b => adv M p a - adv M p b) p) y - p y = p y * adv M p y := by
  have hsk : Skew fun a b => adv M p a - adv M p b := fun a b => by ring
  rw [prop1_step hsk p y]
  congr 1
  show ∑ x, (adv M p y - adv M p x) * p x = adv M p y
  have h0 := sum_p_adv hM p
  have e : ∑ x, (adv M p y - adv M p x) * p x = adv M p y * ∑ x, p x - ∑ x, adv M p x * p x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e, hs, h0]; ring

omit [DecidableEq C] in
/-- **Proposition 7 (6).** For every lottery some score from p is at least zero (so the least
    value −max_y g_y of the part without strategic effect is at most zero), and it is zero
    exactly for the maximal lotteries (`prop7d`). -/
theorem prop7f {M : C → C → ℝ} (hM : Skew M) {p : C → ℝ} (hp : IsLot p) :
    ∃ y, 0 ≤ adv M p y := by
  by_contra h
  push Not at h
  have hz := sum_p_adv hM p
  obtain ⟨y, hy⟩ : ∃ y, 0 < p y := by
    by_contra h'
    push Not at h'
    have : ∑ x, p x ≤ 0 := Finset.sum_nonpos fun x _ => h' x
    linarith [hp.2]
  have : ∑ x, adv M p x * p x < ∑ _x : C, (0 : ℝ) :=
    Finset.sum_lt_sum (fun x _ => mul_nonpos_of_nonpos_of_nonneg (h x).le (hp.1 x))
      ⟨y, mem_univ y, mul_neg_of_neg_of_pos (h y) hy⟩
  rw [Finset.sum_const_zero] at this; linarith


omit [DecidableEq C] in
/-- **Proposition 7 (3)**, the first part. Paying the player who names x the score g_p(x),
    whatever the other names, is a game with the potential g_p(x) + g_p(y): a change of name by
    either player changes her payoff and the potential by the same amount; and
    M x y = g_p(x) + (−g_p(y)) + c_p(x, y), the second term not depending on the first player's
    own name. Since the payoff g_p(x) does not depend on the other's name, a candidate with the
    largest score from p is a dominant choice; that needs no proof beyond the definition. -/
theorem prop7_potential (M : C → C → ℝ) (p : C → ℝ) :
    (∀ x x' y : C, adv M p x' - adv M p x =
        (adv M p x' + adv M p y) - (adv M p x + adv M p y)) ∧
      (∀ x y y' : C, adv M p y' - adv M p y =
        (adv M p x + adv M p y') - (adv M p x + adv M p y)) ∧
      ∀ x y : C, M x y = adv M p x + -adv M p y + cpart M p x y := by
  refine ⟨fun _ _ _ => by ring, fun _ _ _ => by ring, fun x y => by unfold cpart; ring⟩

end LotteryChannel
