module

public import Mathlib

@[expose] public section

/-!
# Power and rest with lotteries

*Power and Rest with Lotteries* (`notes/alignment/power-and-rest-lotteries.md`), Propositions 1
and 2. Voters `V` have utilities `u i` over finitely many candidates, extended to lotteries by
expectation (`val`). Under the rule with threshold k, a coalition T secures, as a factor on the
value of a lottery it chooses (`coef`): everything if it has at least k members, its share |T|/n
if the others cannot assemble k, and nothing otherwise. T blocks a lottery if it can secure
something every member strictly prefers (`Blocks`); the core is what no coalition blocks
(`InCore`).

* `nash_in_core`: **Proposition 1, the core is not empty.** For k = n, with utilities between 0
  and 1 and each voter's best at 1, a lottery that maximises the product of the utilities exists
  and is in the core. The first-order condition at the maximum, `Σ_i u_i(r)/u_i(p) ≤ n`, is
  `foc`, from the one-sided derivative of the product along the segment towards r.
* `core_favourite`, `core_one_over_n`: at a lottery of the core some member of a coalition of t
  voters with a common favourite has at least t/n, and every voter has at least 1/n.
* `not_every_member`: not *each* member of such a coalition has at least t/n: with utilities
  (1, 1/4, 0), (1, 1/2, 0), (0, 1, 7/8) over A, B, C the lottery 1/3 A + 2/3 B is in the core,
  the first two voters share the favourite A, and the first has 1/2.
* `nash_foc`, `nash_favourite`: at a lottery that maximises the product, the inverses of the
  utilities of the members of such a coalition add up to at most n, so their harmonic mean is at
  least t/n. `nash_not_every_member`: with utilities (1, 0, 0), (1, 0, 1), (0, 0, 1) the
  lottery 1/2 A + 1/2 C maximises the product, the bound is attained, and the first voter has
  1/2 < 2/3.
* `WBlocks`, `InStrongCore`: blocking with weak gains (no member worse off, one strictly
  better) and the strong core. `strong_core_sub`: it lies in the core. `nash_strong`,
  `strong_core_nonempty`: under unanimity the product-maximising lottery is in it.
  `strong_core_favourite`: a coalition with a common favourite has a member above t/n or all
  members at t/n. `ex3_not_strong`, `ex4_strong`: the first example above leaves the strong
  core, the second stays in it.
* `ballot`, `Acceptable`: the random ballot and the lotteries every voter likes at least as
  much. `acceptable_favourite`: these give every member of a coalition with a common favourite
  t/n. `ex5_only`, `ex5_blocked`, `ex5_disjoint`: with four voters and utilities
  (4/5, 0, 1), (4/5, 1, 0), (4/5, 1, 0), (0, 1/2, 1) the random ballot is the only acceptable
  lottery and the first three voters block it, so no acceptable lottery is in the core.
* `two_candidates`: **Proposition 2.** With two candidates, a supporters of A and n − a of B,
  and n/2 < k ≤ n, the core is the sure election of A if a ≥ k, of B if n − a ≥ k, and otherwise
  the single lottery that gives A the chance a/n. `two_candidates_strong`: the strong core is the
  same, for every threshold.

Differences from the note. The maximum is of the product rather than of the sum of the
logarithms; they are the same lotteries, the product being positive at the maximum. In
`nash_favourite` the average is stated as the sum of the inverses.
-/

open Finset Filter Topology

namespace PowerLotteries

/-! ### The first-order condition at a maximum of a product -/

/-- If moving from the point `a` towards `b` along the segment never raises the product of the
coordinates, then `∑ (b i − a i)/a i ≤ 0`. -/
theorem foc {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hmax : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∏ i, (a i + ε * (b i - a i)) ≤ ∏ i, a i) :
    ∑ i, (b i - a i) / a i ≤ 0 := by
  set f : ℝ → ℝ := fun ε => ∏ i, (a i + ε * (b i - a i)) with hf
  have hd : HasDerivAt f (∑ i, (∏ j ∈ univ.erase i, (a j + 0 * (b j - a j))) • (b i - a i)) 0 := by
    have := HasDerivAt.fun_finsetProd (u := univ) (x := (0 : ℝ))
      (f := fun i ε => a i + ε * (b i - a i)) (f' := fun i => b i - a i)
      (fun i _ => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b i - a i)).const_add (a i))
    exact this
  have hP : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  have hD : ∑ i, (∏ j ∈ univ.erase i, (a j + 0 * (b j - a j))) • (b i - a i)
      = (∏ i, a i) * ∑ i, (b i - a i) / a i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [zero_mul, add_zero, smul_eq_mul]
    rw [← prod_erase_mul univ a (mem_univ i)]
    field_simp [(ha i).ne']
  rw [hD] at hd
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0))
  have hle : (∏ i, a i) * ∑ i, (b i - a i) / a i ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    rw [slope_def_field]
    have h0 : f 0 = ∏ i, a i := by simp [hf]
    have := hmax ε ⟨hε.1.le, hε.2.le⟩
    rw [h0]
    exact div_nonpos_of_nonpos_of_nonneg (by simp only [hf]; linarith) (by linarith [hε.1])
  by_contra h
  push Not at h
  linarith [mul_pos hP h]

/-! ### The rule with threshold k -/

variable {V X : Type*} [Fintype V] [Fintype X]

/-- The lotteries over the candidates. -/
def Lottery (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The expected utility of a lottery. -/
def val (p : X → ℝ) (f : X → ℝ) : ℝ := ∑ x, p x * f x

/-- What a coalition T secures under the threshold k, as a factor on the value of the lottery it
chooses: everything if it has at least k members, its share |T|/n if the others cannot assemble
k, and nothing otherwise. -/
noncomputable def coef (k : ℕ) (T : Finset V) : ℝ :=
  if k ≤ T.card then 1 else if Fintype.card V - k < T.card then (T.card : ℝ) / Fintype.card V
  else 0

/-- T blocks p if it can secure something that every member strictly prefers to p. -/
def Blocks (u : V → X → ℝ) (k : ℕ) (T : Finset V) (p : X → ℝ) : Prop :=
  T.Nonempty ∧ ∃ r, Lottery r ∧ ∀ i ∈ T, val p (u i) < coef k T * val r (u i)

/-- The core: the lotteries no coalition blocks. -/
def InCore (u : V → X → ℝ) (k : ℕ) (p : X → ℝ) : Prop := Lottery p ∧ ∀ T, ¬ Blocks u k T p

lemma val_nonneg {p f : X → ℝ} (hp : Lottery p) (hf : ∀ x, 0 ≤ f x) : 0 ≤ val p f :=
  sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hf x)

lemma val_le_one {p f : X → ℝ} (hp : Lottery p) (hf : ∀ x, f x ≤ 1) : val p f ≤ 1 := by
  calc val p f ≤ ∑ x, p x * 1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hp.1 x)
    _ = 1 := by simp [hp.2]

lemma val_mix (p r f : X → ℝ) (ε : ℝ) :
    val (fun x => p x + ε * (r x - p x)) f = val p f + ε * (val r f - val p f) := by
  simp only [val, add_mul, sum_add_distrib, mul_sum, ← sum_sub_distrib]
  congr 1; exact sum_congr rfl fun x _ => by ring

lemma lottery_mix {p r : X → ℝ} (hp : Lottery p) (hr : Lottery r) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) : Lottery fun x => p x + ε * (r x - p x) := by
  refine ⟨fun x => ?_, ?_⟩
  · nlinarith [hp.1 x, hr.1 x]
  · simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hp.2, hr.2]; ring

/-- The sure lottery on x. -/
def pure [DecidableEq X] (x : X) : X → ℝ := fun y => if y = x then 1 else 0

lemma lottery_pure [DecidableEq X] (x : X) : Lottery (pure x) :=
  ⟨fun y => by unfold pure; split_ifs <;> norm_num, by simp [pure]⟩

lemma val_pure [DecidableEq X] (x : X) (f : X → ℝ) : val (pure x) f = f x := by
  simp [val, pure]

lemma coef_unanimity (T : Finset V) (hT : T.Nonempty) :
    coef (Fintype.card V) T = (T.card : ℝ) / Fintype.card V := by
  unfold coef
  have hle : T.card ≤ Fintype.card V := card_le_univ T
  have hpos : 0 < T.card := card_pos.2 hT
  split_ifs with h1 h2
  · have : T.card = Fintype.card V := le_antisymm hle h1
    rw [this, div_self]; exact_mod_cast (hpos.trans_le hle).ne'
  · rfl
  · omega

/-! ### Proposition 1: unanimity with the proportional fallback -/

variable [DecidableEq V] [DecidableEq X]

/-- **Proposition 1 (unanimity with the proportional fallback), the core is not empty.** With
utilities between 0 and 1 and every voter's best at 1, for `k = n` a lottery that maximises the
product of the voters' utilities exists and is in the core. -/
theorem nash_in_core [Nonempty V] (u : V → X → ℝ) (hu0 : ∀ i x, 0 ≤ u i x)
    (hbest : ∀ i, ∃ x, u i x = 1) :
    ∃ p, InCore u (Fintype.card V) p ∧ (∀ q, Lottery q → ∏ i, val q (u i) ≤ ∏ i, val p (u i)) ∧
      ∀ i, 0 < val p (u i) := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let fav : V → X := fun i => (hbest i).choose
  have hfav : ∀ i, u i (fav i) = 1 := fun i => (hbest i).choose_spec
  -- the random ballot gives every voter at least 1/n
  let rb : X → ℝ := fun x => (Fintype.card V : ℝ)⁻¹ * ∑ i, pure (fav i) x
  have hrb : Lottery rb := by
    refine ⟨fun x => mul_nonneg (by positivity) (sum_nonneg fun i _ => (lottery_pure _).1 x), ?_⟩
    simp only [rb, ← mul_sum]
    rw [sum_comm]; simp [(lottery_pure _).2]
  have hrb_val : ∀ j, (Fintype.card V : ℝ)⁻¹ ≤ val rb (u j) := by
    intro j
    have : val rb (u j) = (Fintype.card V : ℝ)⁻¹ * ∑ i, u j (fav i) := by
      simp only [val, rb, mul_assoc, ← mul_sum, sum_mul]
      congr 1; rw [sum_comm]; exact sum_congr rfl fun i _ => by
        rw [← val, val_pure]
    rw [this]
    have : 1 ≤ ∑ i, u j (fav i) := by
      rw [← hfav j]
      exact single_le_sum (fun i _ => hu0 j _) (mem_univ j)
    nlinarith [inv_pos.2 hn]
  -- a maximiser exists
  have hcont : Continuous fun p : X → ℝ => ∏ i, val p (u i) := by unfold val; fun_prop
  have hclosed : IsClosed {p : X → ℝ | Lottery p} := by
    simp only [Lottery, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
  have hsub : {p : X → ℝ | Lottery p} ⊆ Set.Icc 0 1 := fun p hp =>
    ⟨fun x => hp.1 x, fun x => by
      have := single_le_sum (fun y _ => hp.1 y) (mem_univ x)
      rw [hp.2] at this; exact this⟩
  obtain ⟨p, hp, hmax⟩ := (IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub).exists_isMaxOn
    ⟨rb, hrb⟩ hcont.continuousOn
  have hmax' : ∀ q, Lottery q → ∏ i, val q (u i) ≤ ∏ i, val p (u i) := fun q hq => hmax hq
  -- every voter has a positive utility at p
  have hpos : ∀ j, 0 < val p (u j) := by
    have hP : 0 < ∏ i, val p (u i) :=
      lt_of_lt_of_le (prod_pos fun i _ => lt_of_lt_of_le (inv_pos.2 hn) (hrb_val i)) (hmax' rb hrb)
    intro j
    rcases (val_nonneg hp (hu0 j)).lt_or_eq with h | h
    · exact h
    · exact absurd (prod_eq_zero (mem_univ j) h.symm) hP.ne'
  refine ⟨p, ⟨hp, ?_⟩, hmax', hpos⟩
  rintro T ⟨hT, r, hr, hbl⟩
  -- the first-order condition
  have hfoc := foc (fun i => val p (u i)) (fun i => val r (u i)) hpos (fun ε hε => by
    have := hmax' _ (lottery_mix hp hr hε.1 hε.2)
    simpa only [val_mix] using this)
  rw [coef_unanimity T hT] at hbl
  -- members of T have a ratio above n/|T|
  have hT0 : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 hT
  have hratio : ∀ i ∈ T, (Fintype.card V : ℝ) / T.card < val r (u i) / val p (u i) := by
    intro i hi
    have := hbl i hi
    rw [div_lt_div_iff₀ hT0 (hpos i)]
    calc (Fintype.card V : ℝ) * val p (u i) < Fintype.card V * (T.card / Fintype.card V * val r (u i)) :=
          mul_lt_mul_of_pos_left this hn
      _ = val r (u i) * T.card := by field_simp
  have hsumT : (Fintype.card V : ℝ) < ∑ i ∈ T, val r (u i) / val p (u i) := by
    calc (Fintype.card V : ℝ) = ∑ i ∈ T, (Fintype.card V : ℝ) / T.card := by
          rw [sum_const, nsmul_eq_mul]; field_simp
      _ < _ := sum_lt_sum_of_nonempty hT hratio
  have hsumall : ∑ i ∈ T, val r (u i) / val p (u i) ≤ ∑ i, val r (u i) / val p (u i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ =>
      div_nonneg (val_nonneg hr (hu0 i)) (hpos i).le
  have : ∑ i, (val r (u i) - val p (u i)) / val p (u i) = ∑ i, val r (u i) / val p (u i)
      - Fintype.card V := by
    have e : ∀ i, (val r (u i) - val p (u i)) / val p (u i) = val r (u i) / val p (u i) - 1 :=
      fun i => by field_simp [(hpos i).ne']
    simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith

omit [DecidableEq X] in
/-- The first-order condition at a lottery that maximises the product of the utilities, all of
them positive there: `Σ_i u_i(r)/u_i(p) ≤ n` for every lottery r. -/
theorem nash_foc (u : V → X → ℝ) {p : X → ℝ} (hp : Lottery p) (hpos : ∀ i, 0 < val p (u i))
    (hmax : ∀ q, Lottery q → ∏ i, val q (u i) ≤ ∏ i, val p (u i)) {r : X → ℝ} (hr : Lottery r) :
    ∑ i, val r (u i) / val p (u i) ≤ Fintype.card V := by
  have hfoc := foc (fun i => val p (u i)) (fun i => val r (u i)) hpos (fun ε hε => by
    have := hmax _ (lottery_mix hp hr hε.1 hε.2)
    simpa only [val_mix] using this)
  have : ∑ i, (val r (u i) - val p (u i)) / val p (u i) = ∑ i, val r (u i) / val p (u i)
      - Fintype.card V := by
    have e : ∀ i, (val r (u i) - val p (u i)) / val p (u i) = val r (u i) / val p (u i) - 1 :=
      fun i => by field_simp [(hpos i).ne']
    simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- **Proposition 1, the shares at the product-maximising lottery.** For a coalition whose
members have a common favourite, the inverses of the members' utilities add up to at most n: the
harmonic mean of their utilities is at least t/n. -/
theorem nash_favourite (u : V → X → ℝ) (hu0 : ∀ i x, 0 ≤ u i x) {p : X → ℝ} (hp : Lottery p)
    (hpos : ∀ i, 0 < val p (u i))
    (hmax : ∀ q, Lottery q → ∏ i, val q (u i) ≤ ∏ i, val p (u i))
    (T : Finset V) (x : X) (hx : ∀ i ∈ T, u i x = 1) :
    ∑ i ∈ T, 1 / val p (u i) ≤ Fintype.card V := by
  refine le_trans ?_ (nash_foc u hp hpos hmax (lottery_pure x))
  calc ∑ i ∈ T, 1 / val p (u i) = ∑ i ∈ T, val (pure x) (u i) / val p (u i) :=
        sum_congr rfl fun i hi => by rw [val_pure, hx i hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ =>
        div_nonneg (val_nonneg (lottery_pure x) (hu0 i)) (hpos i).le

/-! ### Blocking with weak gains -/

/-- T blocks p weakly if it can secure something that no member likes less than p and some
member strictly prefers. -/
def WBlocks (u : V → X → ℝ) (k : ℕ) (T : Finset V) (p : X → ℝ) : Prop :=
  ∃ r, Lottery r ∧ (∀ i ∈ T, val p (u i) ≤ coef k T * val r (u i)) ∧
    ∃ i ∈ T, val p (u i) < coef k T * val r (u i)

/-- The strong core: the lotteries no coalition blocks even weakly. -/
def InStrongCore (u : V → X → ℝ) (k : ℕ) (p : X → ℝ) : Prop :=
  Lottery p ∧ ∀ T, ¬ WBlocks u k T p

omit [DecidableEq V] [DecidableEq X] in
/-- The strong core lies in the core. -/
theorem strong_core_sub (u : V → X → ℝ) (k : ℕ) {p : X → ℝ} (hp : InStrongCore u k p) :
    InCore u k p := by
  refine ⟨hp.1, fun T hb => hp.2 T ?_⟩
  obtain ⟨hT, r, hr, h⟩ := hb
  obtain ⟨i, hi⟩ := hT
  exact ⟨r, hr, fun j hj => (h j hj).le, i, hi, h i hi⟩

omit [DecidableEq X] in
/-- Under unanimity a lottery that maximises the product of the utilities, all positive there,
is in the strong core. -/
theorem nash_strong (u : V → X → ℝ) (hu0 : ∀ i x, 0 ≤ u i x) {p : X → ℝ} (hp : Lottery p)
    (hpos : ∀ i, 0 < val p (u i))
    (hmax : ∀ q, Lottery q → ∏ i, val q (u i) ≤ ∏ i, val p (u i)) :
    InStrongCore u (Fintype.card V) p := by
  refine ⟨hp, ?_⟩
  rintro T ⟨r, hr, hw, i0, hi0, hs⟩
  have hT : T.Nonempty := ⟨i0, hi0⟩
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i0⟩
  have hT0 : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 hT
  rw [coef_unanimity T hT] at hw hs
  have hfoc := nash_foc u hp hpos hmax hr
  have hratio : ∀ i ∈ T, (Fintype.card V : ℝ) / T.card ≤ val r (u i) / val p (u i) := by
    intro i hi
    rw [div_le_div_iff₀ hT0 (hpos i)]
    calc (Fintype.card V : ℝ) * val p (u i) ≤ Fintype.card V * (T.card / Fintype.card V * val r (u i)) :=
          mul_le_mul_of_nonneg_left (hw i hi) hn.le
      _ = val r (u i) * T.card := by field_simp
  have hratio0 : (Fintype.card V : ℝ) / T.card < val r (u i0) / val p (u i0) := by
    rw [div_lt_div_iff₀ hT0 (hpos i0)]
    calc (Fintype.card V : ℝ) * val p (u i0) < Fintype.card V * (T.card / Fintype.card V * val r (u i0)) :=
          mul_lt_mul_of_pos_left hs hn
      _ = val r (u i0) * T.card := by field_simp
  have hsumT : (Fintype.card V : ℝ) < ∑ i ∈ T, val r (u i) / val p (u i) := by
    calc (Fintype.card V : ℝ) = ∑ i ∈ T, (Fintype.card V : ℝ) / T.card := by
          rw [sum_const, nsmul_eq_mul]; field_simp
      _ < _ := sum_lt_sum hratio ⟨i0, hi0, hratio0⟩
  have hsumall : ∑ i ∈ T, val r (u i) / val p (u i) ≤ ∑ i, val r (u i) / val p (u i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ =>
      div_nonneg (val_nonneg hr (hu0 i)) (hpos i).le
  linarith

/-- **Proposition 1 with weak blocking.** Under unanimity the strong core is not empty. -/
theorem strong_core_nonempty [Nonempty V] (u : V → X → ℝ) (hu0 : ∀ i x, 0 ≤ u i x)
    (hbest : ∀ i, ∃ x, u i x = 1) : ∃ p, InStrongCore u (Fintype.card V) p := by
  obtain ⟨p, hc, hmax, hpos⟩ := nash_in_core u hu0 hbest
  exact ⟨p, nash_strong u hu0 hc.1 hpos hmax⟩

omit [DecidableEq V] in
/-- In the strong core, a coalition of t voters with a common favourite has a member with more
than t/n, or all its members have exactly t/n. -/
theorem strong_core_favourite (u : V → X → ℝ) {p : X → ℝ}
    (hp : InStrongCore u (Fintype.card V) p) (T : Finset V) (hT : T.Nonempty) (x : X)
    (hx : ∀ i ∈ T, u i x = 1) :
    (∃ i ∈ T, (T.card : ℝ) / Fintype.card V < val p (u i)) ∨
      ∀ i ∈ T, val p (u i) = (T.card : ℝ) / Fintype.card V := by
  by_contra h
  push Not at h
  obtain ⟨h1, i, hi, hne⟩ := h
  refine hp.2 T ⟨pure x, lottery_pure x, fun j hj => ?_, i, hi, ?_⟩
  · rw [coef_unanimity T hT, val_pure, hx j hj, mul_one]; exact h1 j hj
  · rw [coef_unanimity T hT, val_pure, hx i hi, mul_one]; exact lt_of_le_of_ne (h1 i hi) hne

omit [DecidableEq V] in
/-- **Proposition 1, the shares.** Under unanimity, at a lottery of the core some member of a
coalition of t voters with a common favourite has at least t/n. -/
theorem core_favourite (u : V → X → ℝ) {p : X → ℝ} (hp : InCore u (Fintype.card V) p)
    (T : Finset V) (hT : T.Nonempty) (x : X) (hx : ∀ i ∈ T, u i x = 1) :
    ∃ i ∈ T, (T.card : ℝ) / Fintype.card V ≤ val p (u i) := by
  by_contra h
  push Not at h
  refine hp.2 T ⟨hT, pure x, lottery_pure x, fun i hi => ?_⟩
  rw [coef_unanimity T hT, val_pure, hx i hi, mul_one]
  exact h i hi

omit [DecidableEq V] in
/-- Every voter has at least 1/n at a lottery of the core. -/
theorem core_one_over_n (u : V → X → ℝ) (hbest : ∀ i, ∃ x, u i x = 1) {p : X → ℝ}
    (hp : InCore u (Fintype.card V) p) (i : V) : (1 : ℝ) / Fintype.card V ≤ val p (u i) := by
  obtain ⟨x, hx⟩ := hbest i
  obtain ⟨j, hj, h⟩ := core_favourite u hp {i} (singleton_nonempty i) x (by simpa using hx)
  rw [mem_singleton] at hj; subst hj
  simpa using h

/-! ### Proposition 2: two candidates -/

section Two

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two candidates, `true` for A and `false` for B; voter i supports `side i`. -/
def u2 (side : V → Bool) (i : V) (x : Bool) : ℝ := if x = side i then 1 else 0

/-- The supporters of A. -/
def supA (side : V → Bool) : Finset V := univ.filter fun i => side i = true

/-- The supporters of B. -/
def supB (side : V → Bool) : Finset V := univ.filter fun i => side i = false

omit [Fintype V] [DecidableEq V] in
lemma val_u2 (side : V → Bool) (p : Bool → ℝ) (i : V) : val p (u2 side i) = p (side i) := by
  cases h : side i <;> simp [val, u2, h]

omit [DecidableEq V] in
lemma card_supB (side : V → Bool) : (supB side).card = Fintype.card V - (supA side).card := by
  have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun i => side i = true)
  simp only [Bool.not_eq_true, card_univ] at this
  unfold supA supB; omega

omit [DecidableEq V] in
lemma coef_all (k : ℕ) (T : Finset V) (h : k ≤ T.card) : coef k T = 1 := by
  unfold coef; simp [h]

omit [DecidableEq V] in
lemma coef_mid (k : ℕ) (T : Finset V) (h1 : T.card < k) (h2 : Fintype.card V - k < T.card) :
    coef k T = (T.card : ℝ) / Fintype.card V := by
  unfold coef; simp [not_le.2 h1, h2]

omit [DecidableEq V] in
lemma coef_none (k : ℕ) (T : Finset V) (h1 : T.card < k) (h2 : T.card ≤ Fintype.card V - k) :
    coef k T = 0 := by
  unfold coef; simp [not_le.2 h1, not_lt.2 h2]

omit [DecidableEq V] in
lemma coef_le_one (k : ℕ) (T : Finset V) : coef k T ≤ 1 := by
  unfold coef
  split_ifs
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast card_le_univ T
  · norm_num

omit [DecidableEq V] in
lemma coef_le_share (k : ℕ) (T : Finset V) (h : T.card < k) :
    coef k T ≤ (T.card : ℝ) / Fintype.card V := by
  unfold coef
  split_ifs with h1
  · omega
  · exact le_rfl
  · positivity

/-- **Proposition 2 (two candidates).** With a supporters of A and n − a of B, and a threshold
n/2 < k ≤ n: the core is the sure election of A if a ≥ k, that of B if n − a ≥ k, and otherwise
the single lottery that gives A the chance a/n. -/
theorem two_candidates (side : V → Bool) (k : ℕ) (hk : Fintype.card V < 2 * k)
    (hkn : k ≤ Fintype.card V) (p : Bool → ℝ) :
    InCore (u2 side) k p ↔ Lottery p ∧ p true =
      (if k ≤ (supA side).card then 1 else if k ≤ (supB side).card then 0
        else ((supA side).card : ℝ) / Fintype.card V) := by
  have hB := card_supB side
  set a := (supA side).card with ha
  set n := Fintype.card V with hn
  have hval := val_u2 side
  have hlot : ∀ q : Bool → ℝ, Lottery q → q false = 1 - q true ∧ 0 ≤ q true ∧ q true ≤ 1 := by
    intro q hq
    have := hq.2; simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false,
      not_false_eq_true, sum_insert, sum_singleton] at this
    exact ⟨by linarith, hq.1 true, by linarith [hq.1 false]⟩
  have hmemA : ∀ i, i ∈ supA side ↔ side i = true := fun i => by simp [supA]
  have hmemB : ∀ i, i ∈ supB side ↔ side i = false := fun i => by simp [supB]
  have hcoefA : a < k → n - k < a → coef k (supA side) = (a : ℝ) / n := fun h1 h2 => by
    exact coef_mid k _ (by omega) (by omega)
  have hcoefB : (supB side).card < k → n - k < (supB side).card →
      coef k (supB side) = ((supB side).card : ℝ) / n := fun h1 h2 => by
    exact coef_mid k _ (by omega) (by omega)
  constructor
  · rintro ⟨hp, hcore⟩
    obtain ⟨hpf, hp0, hp1⟩ := hlot p hp
    refine ⟨hp, ?_⟩
    split_ifs with h1 h2
    · -- the supporters of A block anything short of A
      by_contra hne
      have hlt : p true < 1 := lt_of_le_of_ne hp1 hne
      refine hcore (supA side) ⟨card_pos.1 (by omega), pure true, lottery_pure true,
        fun i hi => ?_⟩
      rw [hval, val_pure, (hmemA i).1 hi]
      rw [coef_all k _ h1]; simpa [u2, (hmemA i).1 hi] using hlt
    · by_contra hne
      have hlt : 0 < p true := lt_of_le_of_ne hp0 (Ne.symm hne)
      refine hcore (supB side) ⟨card_pos.1 (by omega), pure false, lottery_pure false,
        fun i hi => ?_⟩
      rw [hval, val_pure, (hmemB i).1 hi]
      rw [coef_all k _ h2]; simp [u2, (hmemB i).1 hi]; linarith
    · push Not at h1 h2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rcases lt_trichotomy (p true) ((a : ℝ) / n) with hlt | heq | hgt
      · exfalso
        refine hcore (supA side) ⟨card_pos.1 (by omega), pure true, lottery_pure true,
          fun i hi => ?_⟩
        rw [hval, val_pure, (hmemA i).1 hi, hcoefA h1 (by omega)]
        simpa [u2, (hmemA i).1 hi] using hlt
      · exact heq
      · exfalso
        refine hcore (supB side) ⟨card_pos.1 (by omega), pure false, lottery_pure false,
          fun i hi => ?_⟩
        rw [hval, val_pure, (hmemB i).1 hi, hcoefB h2 (by omega), hpf]
        simp only [u2, (hmemB i).1 hi, ite_true, mul_one]
        rw [hB]
        have : ((n - a : ℕ) : ℝ) = n - a := by rw [Nat.cast_sub (by omega)]
        rw [this, sub_div, div_self hn0.ne']
        linarith
  · rintro ⟨hp, hval_p⟩
    obtain ⟨hpf, hp0, hp1⟩ := hlot p hp
    refine ⟨hp, ?_⟩
    rintro T ⟨hT, r, hr, hbl⟩
    obtain ⟨hrf, hr0, hr1⟩ := hlot r hr
    have hc1 := coef_le_one (V := V) k T
    have hcnn : 0 ≤ coef k T := by unfold coef; split_ifs <;> positivity
    -- what each side needs
    have hA : ∀ i ∈ T, side i = true → p true < coef k T * r true := fun i hi hs => by
      have := hbl i hi; rwa [hval, hval, hs] at this
    have hBs : ∀ i ∈ T, side i = false → p false < coef k T * r false := fun i hi hs => by
      have := hbl i hi; rwa [hval, hval, hs] at this
    -- both sides in T is impossible
    have hboth : ¬ ((∃ i ∈ T, side i = true) ∧ ∃ j ∈ T, side j = false) := by
      rintro ⟨⟨i, hi, hsi⟩, ⟨j, hj, hsj⟩⟩
      have h1 := hA i hi hsi; have h2 := hBs j hj hsj
      rw [hpf] at h2; rw [hrf] at h2
      nlinarith
    have hTsub : T ⊆ supA side ∨ T ⊆ supB side := by
      by_contra hc
      push Not at hc
      obtain ⟨⟨i, hiT, hiA⟩, ⟨j, hjT, hjB⟩⟩ := (not_subset.1 hc.1), (not_subset.1 hc.2)
      rw [hmemA] at hiA; rw [hmemB] at hjB
      exact hboth ⟨⟨j, hjT, by simpa using hjB⟩, ⟨i, hiT, by simpa using hiA⟩⟩
    obtain ⟨i₀, hi₀⟩ := hT
    split_ifs at hval_p with h1 h2
    · -- p is the sure election of A
      rcases hTsub with hs | hs
      · have := hA i₀ hi₀ ((hmemA i₀).1 (hs hi₀)); rw [hval_p] at this; nlinarith
      · have hcard : T.card ≤ n - a := hB ▸ card_le_card hs
        have hc0 : coef k T = 0 := coef_none k T (by omega) (by omega)
        have := hBs i₀ hi₀ ((hmemB i₀).1 (hs hi₀)); rw [hc0, hpf, hval_p] at this; linarith
    · rcases hTsub with hs | hs
      · have hcard : T.card ≤ a := card_le_card hs
        have hc0 : coef k T = 0 := coef_none k T (by omega) (by omega)
        have := hA i₀ hi₀ ((hmemA i₀).1 (hs hi₀)); rw [hc0, hval_p] at this; linarith
      · have := hBs i₀ hi₀ ((hmemB i₀).1 (hs hi₀)); rw [hpf, hval_p] at this; nlinarith
    · push Not at h1 h2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rcases hTsub with hs | hs
      · have hcard : T.card ≤ a := card_le_card hs
        have hcs := coef_le_share k T (by omega)
        have hle : (T.card : ℝ) / n ≤ (a : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) hn0.le
        have := hA i₀ hi₀ ((hmemA i₀).1 (hs hi₀)); rw [hval_p] at this; nlinarith
      · have hcard : T.card ≤ n - a := hB ▸ card_le_card hs
        have hcs := coef_le_share k T (by omega)
        have hle : (T.card : ℝ) / n ≤ ((n - a : ℕ) : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) hn0.le
        have hsub : ((n - a : ℕ) : ℝ) = n - a := by rw [Nat.cast_sub (by omega)]
        rw [hsub, sub_div, div_self hn0.ne'] at hle
        have := hBs i₀ hi₀ ((hmemB i₀).1 (hs hi₀)); rw [hpf, hval_p] at this; nlinarith

omit [DecidableEq V] in
/-- **Proposition 2 for the strong core.** With two candidates a coalition that blocks weakly blocks:
with members of both sides it would need a lottery whose two chances add up to more than 1. So the
strong core is the core, for every threshold. -/
theorem two_candidates_strong (side : V → Bool) (k : ℕ) (p : Bool → ℝ) :
    InStrongCore (u2 side) k p ↔ InCore (u2 side) k p := by
  refine ⟨strong_core_sub _ _, fun h => ⟨h.1, ?_⟩⟩
  rintro T ⟨r, hr, hle, i, hi, hlt⟩
  refine h.2 T ⟨⟨i, hi⟩, r, hr, fun j hj => ?_⟩
  simp only [val_u2] at hle hlt ⊢
  by_cases hs : side j = side i
  · rw [hs]; exact hlt
  · exfalso
    have e : ∀ q : Bool → ℝ, Lottery q → q (side j) + q (side i) = 1 := fun q hq => by
      have h1 := hq.2
      rw [Fintype.sum_bool] at h1
      revert hs
      cases side j <;> cases side i <;> intro hs <;> first | exact absurd rfl hs | linarith
    have h1 := hle j hj
    have h2 : coef k T * r (side j) + coef k T * r (side i) = coef k T := by
      rw [← mul_add, e r hr, mul_one]
    linarith [e p h.1, coef_le_one k T]

end Two

end PowerLotteries

/-! ### Not every member of such a coalition has t/n -/

namespace PowerLotteries

/-- Three voters over A, B, C (encoded 0, 1, 2): voters 0 and 1 have the favourite A. -/
noncomputable def u3 : Fin 3 → Fin 3 → ℝ := ![![1, 1/4, 0], ![1, 1/2, 0], ![0, 1, 7/8]]

/-- The lottery 1/3 A + 2/3 B. -/
noncomputable def p3 : Fin 3 → ℝ := ![1/3, 2/3, 0]

/-- **A counterexample to the note's second statement of Proposition 1.** Under unanimity the
lottery 1/3 A + 2/3 B is in the core, voters 0 and 1 share the favourite A, and voter 0 has
1/2 < 2/3. -/
theorem not_every_member : InCore u3 3 p3 ∧ u3 0 0 = 1 ∧ u3 1 0 = 1 ∧ val p3 (u3 0) < 2 / 3 := by
  have hval : ∀ (q : Fin 3 → ℝ) (i : Fin 3), val q (u3 i) = q 0 * u3 i 0 + q 1 * u3 i 1 + q 2 * u3 i 2 :=
    fun q i => by simp [val, Fin.sum_univ_three]
  have hu1 : ∀ i x, u3 i x ≤ 1 := by intro i x; fin_cases i <;> fin_cases x <;> norm_num [u3]
  refine ⟨⟨⟨fun x => by fin_cases x <;> norm_num [p3], by simp [p3, Fin.sum_univ_three]; norm_num⟩,
    ?_⟩, by simp [u3], by simp [u3], by rw [hval]; norm_num [p3, u3]⟩
  rintro T ⟨hT, r, hr, hbl⟩
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hc := coef_unanimity (V := Fin 3) T hT
  rw [hcard] at hc
  push_cast at hc
  have hr0 := hr.1 0; have hr1 := hr.1 1; have hr2 := hr.1 2
  have hrs : r 0 + r 1 + r 2 = 1 := by simpa [Fin.sum_univ_three] using hr.2
  have hb : ∀ i ∈ T, val p3 (u3 i) < (T.card : ℝ) / 3 := fun i hi =>
    lt_of_lt_of_le (by rw [← hc]; exact hbl i hi)
      (mul_le_of_le_one_right (by positivity) (val_le_one hr (hu1 i)))
  by_cases h3 : T.card = 3
  · have hU : T = univ := eq_univ_of_card T (by simpa using h3)
    have h0 := hbl 0 (by simp [hU]); have h1 := hbl 1 (by simp [hU]); have h2 := hbl 2 (by simp [hU])
    rw [hc, h3] at h0 h1 h2
    simp only [hval] at h0 h1 h2
    norm_num [p3, u3] at h0 h1 h2
    linarith
  · have hle : T.card ≤ 2 := by have := card_le_univ T; simp at this; omega
    have hle' : (T.card : ℝ) ≤ 2 := by exact_mod_cast hle
    have hsub : T ⊆ {0} := by
      intro i hi
      have := hb i hi
      rw [hval] at this
      fin_cases i <;> simp [p3, u3] at this ⊢ <;> norm_num at this <;> linarith
    have h1 : T.card ≤ 1 := (card_le_card hsub).trans (by simp)
    obtain ⟨i, hi⟩ := hT
    have := hb i hi
    have hi0 : i = 0 := by simpa using hsub hi
    subst hi0
    rw [hval] at this
    have hT1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast h1
    norm_num [p3, u3] at this
    linarith


/-- Three voters over A, B, C: voters 0 and 1 have the favourite A, and voter 1 values C as
highly. -/
noncomputable def u4 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![1, 0, 1], ![0, 0, 1]]

/-- The lottery 1/2 A + 1/2 C. -/
noncomputable def p4 : Fin 3 → ℝ := ![1/2, 0, 1/2]

/-- **Not at the product-maximising lottery either.** The lottery 1/2 A + 1/2 C maximises the
product of the utilities, voters 0 and 1 share the favourite A, and voter 0 has 1/2 < 2/3. The
inverses of their utilities add up to 3, so the bound of `nash_favourite` is attained. -/
theorem nash_not_every_member :
    Lottery p4 ∧ (∀ q, Lottery q → ∏ i, val q (u4 i) ≤ ∏ i, val p4 (u4 i)) ∧
      val p4 (u4 0) = 1 / 2 ∧ 1 / val p4 (u4 0) + 1 / val p4 (u4 1) = 3 := by
  have hval : ∀ (q : Fin 3 → ℝ) (i : Fin 3),
      val q (u4 i) = q 0 * u4 i 0 + q 1 * u4 i 1 + q 2 * u4 i 2 :=
    fun q i => by simp [val, Fin.sum_univ_three]
  refine ⟨⟨fun x => by fin_cases x <;> norm_num [p4], by simp [p4, Fin.sum_univ_three]; norm_num⟩,
    ?_, by rw [hval]; norm_num [p4, u4], by rw [hval, hval]; norm_num [p4, u4]⟩
  intro q hq
  have h0 := hq.1 0; have h1 := hq.1 1; have h2 := hq.1 2
  have hs : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three] using hq.2
  simp only [Fin.prod_univ_three, hval]
  norm_num [p4, u4]
  nlinarith [mul_nonneg h0 h2, sq_nonneg (q 0 - q 2), mul_nonneg (mul_nonneg h0 h2) h1]

/-- The first example leaves the strong core: voters 0 and 1 block it weakly through A. -/
theorem ex3_not_strong : ¬ InStrongCore u3 3 p3 := by
  intro h
  have hval : ∀ (q : Fin 3 → ℝ) (i : Fin 3), val q (u3 i) = q 0 * u3 i 0 + q 1 * u3 i 1 + q 2 * u3 i 2 :=
    fun q i => by simp [val, Fin.sum_univ_three]
  have hc := coef_unanimity (V := Fin 3) ({0, 1} : Finset (Fin 3)) ⟨0, by simp⟩
  rw [Fintype.card_fin] at hc
  have hc' : coef 3 ({0, 1} : Finset (Fin 3)) = 2 / 3 := by rw [hc]; norm_num
  refine h.2 {0, 1} ⟨pure 0, lottery_pure 0, ?_, 0, by simp, ?_⟩
  · intro i hi
    rw [hc', val_pure, hval]
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [p3, u3]
  · rw [hc', val_pure, hval]; norm_num [p3, u3]

/-- The second example stays in the strong core, with voter 0 at 1/2 < 2/3. -/
theorem ex4_strong : InStrongCore u4 3 p4 := by
  obtain ⟨hp, hmax, -, -⟩ := nash_not_every_member
  have hval : ∀ (i : Fin 3), val p4 (u4 i) = p4 0 * u4 i 0 + p4 1 * u4 i 1 + p4 2 * u4 i 2 :=
    fun i => by simp [val, Fin.sum_univ_three]
  have := nash_strong u4 (fun i x => by fin_cases i <;> fin_cases x <;> norm_num [u4]) hp
    (fun i => by rw [hval]; fin_cases i <;> norm_num [p4, u4]) hmax
  simpa using this

/-! ### The core and the lotteries acceptable over the random ballot -/

/-- The random ballot when voter i would choose `fav i`. -/
noncomputable def ballot {V X : Type*} [Fintype V] [DecidableEq X] (fav : V → X) : X → ℝ :=
  fun x => (Fintype.card V : ℝ)⁻¹ * ∑ i, pure (fav i) x

/-- A lottery is acceptable if every voter likes it at least as much as the random ballot. -/
def Acceptable {V X : Type*} [Fintype X] (u : V → X → ℝ) (rb p : X → ℝ) : Prop :=
  ∀ i, val rb (u i) ≤ val p (u i)

lemma val_ballot {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X] (fav : V → X)
    (f : X → ℝ) : val (ballot fav) f = (Fintype.card V : ℝ)⁻¹ * ∑ i, f (fav i) := by
  simp only [val, ballot, mul_assoc, ← mul_sum, sum_mul]
  congr 1; rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [← val, val_pure]

/-- The random ballot gives every member of a coalition of t voters with a common favourite at
least t/n, and so does every acceptable lottery. -/
theorem acceptable_favourite {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]
    (u : V → X → ℝ) (hu0 : ∀ i x, 0 ≤ u i x) (fav : V → X) (T : Finset V) (x : X)
    (hfav : ∀ i ∈ T, fav i = x) (hx : ∀ i ∈ T, u i x = 1) {p : X → ℝ}
    (hp : Acceptable u (ballot fav) p) (j : V) (hj : j ∈ T) :
    (T.card : ℝ) / Fintype.card V ≤ val p (u j) := by
  refine le_trans ?_ (hp j)
  rw [val_ballot, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (T.card : ℝ) = ∑ i ∈ T, u j (fav i) := by
        rw [sum_congr rfl fun i hi => by rw [hfav i hi, hx j hj]]; simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => hu0 j _

/-- Four voters over A, B, C: the first three value A at 4/5, the last at 0. -/
noncomputable def u5 : Fin 4 → Fin 3 → ℝ :=
  ![![4/5, 0, 1], ![4/5, 1, 0], ![4/5, 1, 0], ![0, 1/2, 1]]

/-- Their favourites: C, B, B, C. -/
def fav5 : Fin 4 → Fin 3 := ![2, 1, 1, 2]

lemma val5 (q : Fin 3 → ℝ) (i : Fin 4) :
    val q (u5 i) = q 0 * u5 i 0 + q 1 * u5 i 1 + q 2 * u5 i 2 := by
  simp [val, Fin.sum_univ_three]

lemma ballot5 : ballot fav5 = ![0, 1/2, 1/2] := by
  funext x
  fin_cases x <;> simp [ballot, fav5, Fin.sum_univ_four, pure] <;> norm_num

/-- **The random ballot is the only acceptable lottery** in this electorate. -/
theorem ex5_only {p : Fin 3 → ℝ} (hp : Lottery p) (h : Acceptable u5 (ballot fav5) p) :
    p = ballot fav5 := by
  rw [ballot5] at h ⊢
  have h1 := h 1; have h3 := h 3
  rw [val5, val5] at h1 h3
  have p0 := hp.1 0
  have hs : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.2
  norm_num [u5] at h1 h3
  have e0 : p 0 = 0 := by linarith
  have e1 : p 1 = 1 / 2 := by linarith
  funext x
  fin_cases x
  · simpa using e0
  · simpa using e1
  · simp; linarith

/-- **The first three voters block the random ballot** through A: their share 3/4 of A is
worth 3/5 to each, and the random ballot 1/2. -/
theorem ex5_blocked : Blocks u5 4 ({0, 1, 2} : Finset (Fin 4)) (ballot fav5) := by
  have hc := coef_unanimity (V := Fin 4) ({0, 1, 2} : Finset (Fin 4)) ⟨0, by simp⟩
  rw [Fintype.card_fin] at hc
  have hc' : coef 4 ({0, 1, 2} : Finset (Fin 4)) = 3 / 4 := by rw [hc]; norm_num
  refine ⟨⟨0, by simp⟩, pure 0, lottery_pure 0, fun i hi => ?_⟩
  rw [hc', val_pure, ballot5, val5]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> norm_num [u5]

/-- **No acceptable lottery is in the core** of this electorate. -/
theorem ex5_disjoint {p : Fin 3 → ℝ} (hc : InCore u5 4 p) : ¬ Acceptable u5 (ballot fav5) p := by
  intro h
  rw [ex5_only hc.1 h] at hc
  exact hc.2 _ ex5_blocked

end PowerLotteries
