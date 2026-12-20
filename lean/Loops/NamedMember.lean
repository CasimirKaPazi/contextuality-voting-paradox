/-
  *Loops of Relations* (`notes/loops/loops-of-relations.md`), Section 5b, Proposition 12 (a)
  and (b) and Proposition 13.

  Setting of Proposition 12. A family of maps F q of a set X, one for each q in Q, and a
  naming ν : X → Q; x is at rest under ν when F (ν x) x = x. In the note X is the set of
  lotteries on a finite set; nothing here uses that, so the statements are for any X.

  * `rest_all`: **Proposition 12 (a)**. A point is at rest under every naming exactly when
    every member leaves it in place.
  * `named_spliced`, `rest_none`: **Proposition 12 (b)**, as an instance of
    `CommonPoint.spliced_common`. The maps of the namings are a spliced family on X; so if no
    point is left in place by all members, some naming has no point at rest.

  Setting of Proposition 13. Candidates C, margins M with `M y x` the margin of y over x and
  shares (1 + M)/2, as in `Loops/LotteryChannel.lean`. The channel K_w of the note, "the
  challenger w comes, a voter is drawn, the holder gives way if that voter prefers w", is
  `LotteryChannel.chan M (Pi.single w 1)`, the channel of the sure lottery on w (`K`). The
  channel K̂_w, the same with the majority deciding and the holder staying at a tie, is the
  map x ↦ (w if M w x > 0, else x) as a channel (`Kmaj`).

  * `K_rest`: μ is left in place by K_w exactly when μ_y s(w ≻ y) = 0 for every y ≠ w.
  * `prop13a`: **Proposition 13 (a)**. A lottery is left in place by every K_w exactly when
    it is the sure lottery on a candidate x with M x w = 1 for every w ≠ x, that is, share 1
    against every other: in the encoding of a profile by margins over the number of voters,
    x is first on every ballot (`margin_one_iff`, from `LotteryChannel.share_profile`). Skew symmetry is used only
    for there being at most one such candidate; no bound on the margins is needed.
  * `Kmaj_rest`, `prop13b`: **Proposition 13 (b)**. A lottery (in fact any μ ≥ 0) is left in
    place by every K̂_w exactly when no candidate has a positive margin over a candidate of its
    support. Of skew symmetry only M w w = 0 is used (a candidate does not beat itself).

  * `diag_Kmaj`, `prop13c`: **Proposition 13 (c)** for the signs. With the challenger drawn from
    μ itself the weight of y grows by μ_y Σ_x sgn(M y x) μ_x, so μ is at rest on the diagonal of
    K̂ exactly when it is a maximal lottery of the signs of the margins on its support. For K
    this is `LotteryChannel.prop1` with `prop1_support`.
  * `prop13d`: **Proposition 13 (d)**, for the cycle of three with margins 1/3.

  Not here: Proposition 12 (c), which needs the theorems of Brouwer and Kakutani.
-/
module

public import Mathlib
public import Loops.LotteryChannel
public import Loops.CommonPoint

@[expose] public section

open Finset

namespace NamedMember

/-! ### Proposition 12 (a) and (b) -/

section Naming

variable {X Q : Type*} (F : Q → X → X)

/-- **Proposition 12 (a).** -/
theorem rest_all (x : X) : (∀ ν : X → Q, F (ν x) x = x) ↔ ∀ q, F q x = x :=
  ⟨fun h q => h fun _ => q, fun h ν => h (ν x)⟩

/-- The maps of the namings, as relations, are a spliced family: a naming may be chosen at
    every point separately. -/
theorem named_spliced :
    CommonPoint.Spliced (fun (ν : X → Q) (b y : X) => F (ν b) b = y) :=
  fun c => ⟨fun b => c b b, fun _ _ => Iff.rfl⟩

/-- **Proposition 12 (b)**, with the equivalence it comes from: some point is left in place by
    every member exactly when every naming has a point at rest. -/
theorem rest_common :
    (∃ x, ∀ q, F q x = x) ↔ ∀ ν : X → Q, ∃ x, F (ν x) x = x := by
  rw [← CommonPoint.spliced_common (named_spliced F)]
  exact exists_congr fun x => (rest_all F x).symm

/-- **Proposition 12 (b).** If no point is left in place by all members, some naming has no
    point at rest. -/
theorem rest_none (h : ¬ ∃ x, ∀ q, F q x = x) : ∃ ν : X → Q, ∀ x, F (ν x) x ≠ x := by
  rw [rest_common] at h
  push Not at h
  exact h

end Naming

/-! ### Proposition 13 (a) and (b) -/

open LotteryChannel ClonesMaximal

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- K_w, the channel of the sure lottery on w. -/
noncomputable def K (M : C → C → ℝ) (w : C) : C → C → ℝ := chan M (Pi.single w 1)

lemma push_K (M : C → C → ℝ) (μ : C → ℝ) (w y : C) :
    push μ (K M w) y =
      (if y = w then ∑ x, μ x * share M w x else 0) + μ y * (1 - share M w y) := by
  unfold K
  rw [push_chan]
  by_cases h : y = w
  · subst h; simp [Pi.single_apply]
  · simp [Pi.single_apply, h, Finset.sum_ite_eq']

/-- μ is left in place by K_w exactly when μ_y s(w ≻ y) = 0 for every y ≠ w. -/
theorem K_rest (M : C → C → ℝ) (μ : C → ℝ) (w : C) :
    push μ (K M w) = μ ↔ ∀ y, y ≠ w → μ y * share M w y = 0 := by
  constructor
  · intro h y hy
    have := congrFun h y
    rw [push_K, ite_eq_right hy] at this
    linarith
  · intro h
    funext y
    rw [push_K]
    by_cases hy : y = w
    · subst hy
      rw [ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ y),
        sum_eq_zero fun x hx => h x (ne_of_mem_erase hx)]
      ring
    · rw [ite_eq_right hy]; linarith [h y hy]

/-- **Proposition 13 (a).** A lottery is left in place by every K_w exactly when it is the
    sure lottery on a candidate with margin 1, share 1, against every other. -/
theorem prop13a {M : C → C → ℝ} (hM : Skew M) {μ : C → ℝ} (hμ : IsLot μ) :
    (∀ w, push μ (K M w) = μ) ↔ ∃ x, μ = Pi.single x 1 ∧ ∀ w, w ≠ x → M x w = 1 := by
  constructor
  · intro h
    -- every candidate of the support has margin 1 against every other
    have top : ∀ y, 0 < μ y → ∀ w, w ≠ y → M y w = 1 := fun y hy w hw => by
      have := (K_rest M μ w).1 (h w) y (Ne.symm hw)
      have hs : share M w y = 0 := (mul_eq_zero.1 this).resolve_left hy.ne'
      unfold share at hs; rw [hM y w]; linarith
    obtain ⟨x, hx⟩ : ∃ x, 0 < μ x := by
      by_contra hne; push Not at hne
      have : ∑ x, μ x ≤ 0 := sum_nonpos fun x _ => hne x
      linarith [hμ.2]
    have zero : ∀ y, y ≠ x → μ y = 0 := fun y hyx => by
      by_contra hne
      have hy : 0 < μ y := lt_of_le_of_ne (hμ.1 y) (Ne.symm hne)
      have h1 := top x hx y hyx
      have h2 := top y hy x (Ne.symm hyx)
      rw [hM x y] at h1; linarith
    refine ⟨x, ?_, top x hx⟩
    have hx1 : μ x = 1 := by
      rw [← hμ.2, ← add_sum_erase _ _ (mem_univ x),
        sum_eq_zero fun y hy => zero y (ne_of_mem_erase hy)]
      ring
    funext y
    by_cases hy : y = x
    · subst hy; simp [hx1]
    · simp [hy, zero y hy]
  · rintro ⟨x, rfl, hx⟩ w
    refine (K_rest M _ w).2 fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx
      have : M w y = -1 := by rw [hM w y, hx w (Ne.symm hy)]
      simp [share, this]
    · simp [hyx]

omit [Fintype C] [DecidableEq C] in
/-- In the encoding of a profile of rankings by margins over the number of voters, the margin
    of x over w ≠ x is 1 exactly when every voter puts x above w; so the candidate of
    `prop13a` is first on every ballot. -/
theorem margin_one_iff {V : Type*} [Fintype V] {r : V → C → ℕ}
    (hr : ∀ v, Function.Injective (r v)) (hn : 0 < Fintype.card V) {x w : C} (h : x ≠ w) :
    (StrategyLottery.mg r x w : ℝ) / Fintype.card V = 1 ↔ ∀ v, r v x < r v w := by
  classical
  have hs := share_profile hr hn h
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold share at hs
  simp only at hs
  constructor
  · intro h1 v
    rw [h1] at hs
    have hc : ((univ.filter fun v => r v x < r v w).card : ℝ) = Fintype.card V := by
      field_simp at hs; linarith
    have hc' : (univ.filter fun v => r v x < r v w).card = Fintype.card V := by exact_mod_cast hc
    have := eq_univ_of_card _ hc' ▸ mem_univ v
    exact (mem_filter.1 this).2
  · intro hall
    have hf : (univ.filter fun v => r v x < r v w) = univ := filter_true_of_mem fun v _ => hall v
    rw [hf, card_univ] at hs
    rw [div_self hn'] at hs
    linarith

/-- K̂_w: the holder x gives way to w exactly when w has a positive margin over x. -/
noncomputable def Kmaj (M : C → C → ℝ) (w : C) (x y : C) : ℝ :=
  if y = (if 0 < M w x then w else x) then 1 else 0

lemma push_Kmaj (M : C → C → ℝ) (μ : C → ℝ) (w y : C) :
    push μ (Kmaj M w) y =
      (if y = w then ∑ x ∈ univ.filter (fun x => 0 < M w x), μ x else 0) +
        if 0 < M w y then 0 else μ y := by
  unfold push Kmaj
  have e : ∀ x, μ x * (if y = (if 0 < M w x then w else x) then (1 : ℝ) else 0) =
      (if y = w ∧ 0 < M w x then μ x else 0) +
        (if x = y ∧ ¬ 0 < M w x then μ x else 0) := fun x => by
    by_cases hx : 0 < M w x
    · by_cases hy : y = w
      · simp [hx, hy]
      · simp [hx, hy]
    · by_cases hxy : x = y
      · subst hxy; simp [hx]
      · simp [hx, hxy, Ne.symm hxy]
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib]
  congr 1
  · by_cases hy : y = w
    · simp [hy, sum_filter]
    · simp [hy]
  · rw [sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
    by_cases hc : 0 < M w y <;> simp [hc]

/-- μ is left in place by K̂_w exactly when μ is zero at every candidate that w beats. -/
theorem Kmaj_rest {M : C → C → ℝ} (hM : Skew M) (μ : C → ℝ) (w : C) :
    push μ (Kmaj M w) = μ ↔ ∀ y, 0 < M w y → μ y = 0 := by
  have hww : ¬ 0 < M w w := by rw [diag_zero hM w]; exact lt_irrefl 0
  constructor
  · intro h y hy
    have hyw : y ≠ w := fun e => hww (e ▸ hy)
    have := congrFun h y
    rw [push_Kmaj, ite_eq_right hyw, ite_eq_left hy] at this
    linarith
  · intro h
    funext y
    rw [push_Kmaj]
    by_cases hyw : y = w
    · subst hyw
      have hs : ∑ x ∈ univ.filter (fun x => 0 < M y x), μ x = 0 :=
        sum_eq_zero fun x hx => h x (mem_filter.1 hx).2
      rw [ite_eq_left rfl, hs, ite_eq_right hww, zero_add]
    · rw [ite_eq_right hyw, zero_add]
      split_ifs with hc
      · exact (h y hc).symm
      · rfl

/-- **Proposition 13 (b).** For skew-symmetric margins, μ ≥ 0, in particular a lottery, is
    left in place by every K̂_w exactly when no candidate has a positive margin over a
    candidate of its support. -/
theorem prop13b {M : C → C → ℝ} (hM : Skew M) {μ : C → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    (∀ w, push μ (Kmaj M w) = μ) ↔ ∀ w y, 0 < μ y → ¬ 0 < M w y := by
  simp only [Kmaj_rest hM μ]
  refine ⟨fun h w y hy hw => hy.ne' (h w y hw), fun h w y hw => ?_⟩
  by_contra hne
  exact h w y (lt_of_le_of_ne (hμ y) (Ne.symm hne)) hw

/-- The signs of the margins. -/
noncomputable def sgn (M : C → C → ℝ) (y x : C) : ℝ :=
  (if 0 < M y x then 1 else 0) - if 0 < M x y then 1 else 0

omit [Fintype C] [DecidableEq C] in
lemma sgn_skew (M : C → C → ℝ) : Skew (sgn M) := fun x y => by unfold sgn; ring

/-- With the challenger drawn from the lottery itself the weight of y grows by
    μ_y Σ_x sgn(M y x) μ_x. -/
theorem diag_Kmaj (M : C → C → ℝ) {μ : C → ℝ} (h1 : ∑ x, μ x = 1) (y : C) :
    ∑ w, μ w * push μ (Kmaj M w) y = μ y + μ y * adv (sgn M) μ y := by
  simp only [push_Kmaj, mul_add, sum_add_distrib]
  have e1 : ∑ w, μ w * (if y = w then ∑ x ∈ univ.filter (fun x => 0 < M w x), μ x else 0) =
      μ y * ∑ x, if 0 < M y x then μ x else 0 := by
    rw [sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp [sum_filter]
  have e2 : ∑ w, μ w * (if 0 < M w y then 0 else μ y) =
      μ y * (1 - ∑ w, if 0 < M w y then μ w else 0) := by
    rw [← h1, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun w _ => by split_ifs <;> ring
  have e3 : adv (sgn M) μ y =
      (∑ x, if 0 < M y x then μ x else 0) - ∑ w, if 0 < M w y then μ w else 0 := by
    unfold adv sgn
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [e1, e2, e3]; ring

/-- **Proposition 13 (c), for the signs.** A lottery is at rest on the diagonal of K̂ exactly when
    it is a maximal lottery of the signs of the margins on its support. -/
theorem prop13c (M : C → C → ℝ) {μ : C → ℝ} (hμ : IsLot μ) :
    (∀ y, ∑ w, μ w * push μ (Kmaj M w) y = μ y) ↔
      IsMaxL (fun a b : supp μ => sgn M a b) (fun a : supp μ => μ a) := by
  rw [← prop1_support (sgn_skew M) hμ]
  refine forall_congr' fun y => ?_
  rw [diag_Kmaj M hμ.2]
  constructor <;> intro h <;> linarith

open Classical in
/-- **Proposition 13 (d).** In the cycle abc, bca, cab the naming "a, unless the lottery is a for
    sure, and then b" has no lottery at rest under K. -/
theorem prop13d : ¬∃ μ : Fin 3 → ℝ, IsLot μ ∧
    push μ (K (M3 (1 / 3) (1 / 3) (1 / 3)) (if μ = Pi.single 0 1 then 1 else 0)) = μ := by
  rintro ⟨μ, hμ, h⟩
  by_cases h0 : μ = Pi.single 0 1
  · rw [ite_eq_left h0, K_rest] at h
    have := h 0 (by decide)
    rw [h0] at this
    simp [share, M3] at this
    norm_num at this
  · rw [ite_eq_right h0, K_rest] at h
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have s1 : share (M3 (1 / 3) (1 / 3) (1 / 3)) 0 1 ≠ 0 := by simp [share, M3]; norm_num
    have s2 : share (M3 (1 / 3) (1 / 3) (1 / 3)) 0 2 ≠ 0 := by simp [share, M3]; norm_num
    have m1 := (mul_eq_zero.1 h1).resolve_right s1
    have m2 := (mul_eq_zero.1 h2).resolve_right s2
    have m0 := hμ.2
    rw [Fin.sum_univ_three, m1, m2] at m0
    apply h0
    funext i
    fin_cases i
    · simpa using m0
    · simpa using m1
    · simpa using m2

end NamedMember
