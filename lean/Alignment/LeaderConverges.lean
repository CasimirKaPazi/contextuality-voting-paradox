module

public import Mathlib
public import Alignment.LeaderFictitious
public import Alignment.DistanceToMaximal
public import Alignment.LossBounds

@[expose] public section

/-!
# The leader rule with memory converges in rounds, for any number of candidates

*The Leader Rule with Memory as Fictitious Play* (`notes/alignment/leader-rule-fictitious-play.md`),
Proposition 8: the handicaps grow more slowly than the rounds, for any skew-symmetric margins (zero
margins included), any rule for ties, and uniformly in the starting scores. So the frequencies of
the leaders approach the maximal lotteries. No rate.

The proof goes to long windows. Handicaps, deficits, rounds led and rises of `r` move by a bounded
amount in a round, so rescaled by the length of the window they have Lipschitz limits, which have
derivatives almost everywhere. There (`still`): a candidate with a positive share `n x` of the lead
has deficit zero, a minimum, so its handicap moves as its margin against the leaders; these margins
weighted by the shares add up to zero, and no handicap falls, so the handicap of every candidate
that leads stands still. Then all of the rise of `r` falls into the leads of each of them. If there
are two, `r` stands still; if there is one, its leads are few and `r` rises by a bounded amount in
each. So every handicap stands still.

* `handicaps_slow`: the handicaps, uniformly in the start.
* `margins_vanish`: the margins against the lottery of past leaders.
* `converges`: the distance of the frequencies from the maximal lotteries tends to zero.
* `base_all`: *Bounds on the Loss from Rankings*, Corollary 3, for any number of candidates.
-/

open Finset Filter Topology MeasureTheory

namespace LeaderConverges

open LeaderFictitious LeaderFictitious.Walk

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The rates at one instant. -/
lemma still {m : C → C → ℝ} (hs : ∀ x y, m x y = -m y x) {K e : ℝ} {n a p : C → ℝ}
    (hn : ∀ x, 0 ≤ n x) (hn1 : ∑ x, n x = 1) (ha : ∀ x, 0 ≤ a x) (hp : ∀ x, 0 ≤ p x)
    (hpe : ∑ x, p x = e) (hlow : ∀ x, 0 ≤ a x - (e - p x) / 2)
    (hup : ∀ x, a x - (e - p x) / 2 ≤ K * n x)
    (hone : ∀ x, p x ≤ K * (1 - n x))
    (hlead : ∀ x, 0 < n x → a x = ∑ y, m x y * n y) : ∀ x, a x = 0 := by
  have hz : ∑ x, n x * a x = 0 := by
    have h1 : ∑ x, n x * a x = ∑ x, ∑ y, n x * (m x y * n y) := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hn x).eq_or_lt with h | h
      · simp [← h]
      · rw [hlead x h, mul_sum]
    have h2 : ∑ x, ∑ y, n x * (m x y * n y) = -∑ x, ∑ y, n x * (m x y * n y) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by rw [hs y x]; ring
    linarith
  have h0 : ∀ x, 0 < n x → a x = 0 := fun x hx => by
    have := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hn x) (ha x)).1 hz x (mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hpx : ∀ x, p x ≤ e := fun x => by
    rw [← hpe]; exact single_le_sum (fun y _ => hp y) (mem_univ x)
  have hall : ∀ x, 0 < n x → p x = e := fun x hx => by
    have := hlow x; rw [h0 x hx] at this; linarith [hpx x]
  obtain ⟨u, hu⟩ : ∃ u, 0 < n u := by
    by_contra h
    push Not at h
    have : ∑ x, n x ≤ 0 := sum_nonpos fun x _ => h x
    linarith
  have he : e = 0 := by
    by_cases h2 : ∃ v, v ≠ u ∧ 0 < n v
    · obtain ⟨v, hvu, hv⟩ := h2
      have h3 : p u + p v ≤ e := by
        rw [← hpe, ← sum_pair (Ne.symm hvu)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hp y
      rw [hall u hu, hall v hv] at h3
      have := hp u; rw [hall u hu] at this; linarith
    · push Not at h2
      have h1 : n u = 1 := by
        rw [← hn1]
        exact (sum_eq_single u (fun v _ hv => le_antisymm (h2 v hv) (hn v)) (by simp)).symm
      have h3 := hone u
      rw [h1, hall u hu] at h3
      have := hp u; rw [hall u hu] at this; linarith
  intro x
  rcases (hn x).eq_or_lt with h | h
  · have h1 := hup x
    have h2 := hp x
    have h3 := hpx x
    rw [← h] at h1
    linarith [ha x]
  · exact h0 x h

/-! ### Rescaled limits -/

/-- `g` is the limit of the `F k`, with rounds and values rescaled by `T k`. -/
def Lim (T : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, Tendsto (fun k => F k ⌊s * T k⌋₊ / T k) (hyperfilter ℕ : Filter ℕ) (𝓝 (g s))

variable {T : ℕ → ℕ}

lemma inv_tend (hT : ∀ k, k + 1 ≤ T k) (c : ℝ) :
    Tendsto (fun k => c / (T k : ℝ)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
  have h1 : Tendsto (fun k => (T k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hT k)) tendsto_id)
  exact (h1.const_div_atTop c).mono_left Nat.hyperfilter_le_atTop

lemma Lim.add {F G : ℕ → ℕ → ℝ} {f g : ℝ → ℝ} (hF : Lim T F f) (hG : Lim T G g) :
    Lim T (fun k j => F k j + G k j) (fun s => f s + g s) := fun s =>
  ((hF s).add (hG s)).congr fun k => by ring

lemma Lim.mul {F : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (c : ℝ) (hF : Lim T F f) :
    Lim T (fun k j => c * F k j) (fun s => c * f s) := fun s =>
  ((hF s).const_mul c).congr fun k => by ring

lemma Lim.sub {F G : ℕ → ℕ → ℝ} {f g : ℝ → ℝ} (hF : Lim T F f) (hG : Lim T G g) :
    Lim T (fun k j => F k j - G k j) (fun s => f s - g s) := fun s =>
  ((hF s).sub (hG s)).congr fun k => by ring

lemma Lim.sum {ι : Type*} (S : Finset ι) {F : ι → ℕ → ℕ → ℝ} {f : ι → ℝ → ℝ}
    (hF : ∀ i, Lim T (F i) (f i)) :
    Lim T (fun k j => ∑ i ∈ S, F i k j) (fun s => ∑ i ∈ S, f i s) := fun s =>
  (tendsto_finsetSum S fun i _ => hF i s).congr fun k => by rw [sum_div]

/-- What never falls by more than a constant has a monotone limit. -/
lemma Lim.mono (hT : ∀ k, k + 1 ≤ T k) {F : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (hF : Lim T F f) {c : ℝ}
    (h : ∀ k j j', j ≤ j' → F k j ≤ F k j' + c) : Monotone f := by
  intro s s' hss
  have h1 := (hF s').add (inv_tend hT c)
  rw [add_zero] at h1
  refine le_of_tendsto_of_tendsto' (hF s) h1 fun k => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (h k _ _ (Nat.floor_mono (mul_le_mul_of_nonneg_right hss (Nat.cast_nonneg _))))
    (Nat.cast_nonneg _)

lemma steps {f : ℕ → ℝ} {K : ℝ} (h : ∀ j, |f (j + 1) - f j| ≤ K) (j i : ℕ) :
    |f (j + i) - f j| ≤ K * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := abs_add_le (f (j + i + 1) - f (j + i)) (f (j + i) - f j)
    rw [sub_add_sub_cancel] at this
    rw [← add_assoc]; push_cast; linarith [h (j + i)]

lemma floor_dist {a b : ℝ} (hab : a ≤ b) : ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) ≤ b - a + 1 := by
  rw [Nat.cast_sub (Nat.floor_mono hab)]
  rcases le_or_gt 0 b with h | h
  · linarith [Nat.floor_le h, Nat.lt_floor_add_one a]
  · rw [Nat.floor_of_nonpos h.le, Nat.floor_of_nonpos (hab.trans h.le)]; simp; linarith

/-- What moves by at most `K` in a round has a `K`-Lipschitz limit. -/
lemma Lim.lip (hT : ∀ k, k + 1 ≤ T k) {F : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (hF : Lim T F f) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ k j, |F k (j + 1) - F k j| ≤ K) : LipschitzWith K.toNNReal f := by
  have key : ∀ s s', s ≤ s' → |f s' - f s| ≤ K * (s' - s) := by
    intro s s' hss
    have h1 : Tendsto (fun k => K * (s' - s) + K / (T k : ℝ)) (hyperfilter ℕ : Filter ℕ)
        (𝓝 (K * (s' - s))) := by simpa using (inv_tend hT K).const_add (K * (s' - s))
    refine le_of_tendsto_of_tendsto' (((hF s').sub (hF s)).abs) h1 fun k => ?_
    have hTk : (0 : ℝ) < T k := by exact_mod_cast (Nat.succ_pos k).trans_le (hT k)
    have hle : s * T k ≤ s' * T k := mul_le_mul_of_nonneg_right hss hTk.le
    have h2 := steps (h k) ⌊s * T k⌋₊ (⌊s' * T k⌋₊ - ⌊s * T k⌋₊)
    rw [Nat.add_sub_cancel' (Nat.floor_mono hle)] at h2
    rw [← sub_div, abs_div, abs_of_pos hTk, div_le_iff₀ hTk]
    have h3 := mul_le_mul_of_nonneg_left (floor_dist hle) hK
    have e : (K * (s' - s) + K / T k) * T k = K * (s' * T k - s * T k + 1) := by field_simp
    rw [e]; exact h2.trans h3
  refine LipschitzWith.of_dist_le_mul fun s s' => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  rcases le_total s s' with h1 | h1
  · rw [abs_sub_comm, abs_sub_comm s s', abs_of_nonneg (sub_nonneg.2 h1)]; exact key _ _ h1
  · rw [abs_of_nonneg (sub_nonneg.2 h1)]; exact key _ _ h1

lemma exists_lim (hT : ∀ k, k + 1 ≤ T k) {F : ℕ → ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h0 : ∀ k, |F k 0| ≤ T k) (h : ∀ k j, |F k (j + 1) - F k j| ≤ K) : ∃ f, Lim T F f := by
  have : ∀ s : ℝ, ∃ y, Tendsto (fun k => F k ⌊s * T k⌋₊ / T k) (hyperfilter ℕ : Filter ℕ)
      (𝓝 y) := by
    intro s
    set B := 1 + K * |s|
    have hb : ∀ k, F k ⌊s * T k⌋₊ / T k ∈ Set.Icc (-B) B := by
      intro k
      have hTk : (0 : ℝ) < T k := by exact_mod_cast (Nat.succ_pos k).trans_le (hT k)
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hTk, div_le_iff₀ hTk]
      have h2 := steps (h k) 0 ⌊s * T k⌋₊
      rw [zero_add] at h2
      have h3 : (⌊s * T k⌋₊ : ℝ) ≤ |s| * T k :=
        (Nat.cast_le.2 (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_abs_self s) hTk.le))).trans
          (Nat.floor_le (by positivity))
      have h4 := mul_le_mul_of_nonneg_left h3 hK
      have h5 := abs_add_le (F k ⌊s * T k⌋₊ - F k 0) (F k 0)
      rw [sub_add_cancel] at h5
      have := h0 k
      simp only [B]; nlinarith
    obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun k => F k ⌊s * T k⌋₊ / T k)
      (by rw [le_principal_iff]; exact Filter.eventually_map.2 (Filter.Eventually.of_forall hb))
    exact ⟨y, hy⟩
  choose f hf using this
  exact ⟨f, hf⟩

/-! ### What the walk gives in a round -/

section Walk

variable {W : Walk C}

/-- The rounds led by `x`. -/
noncomputable def led (W : Walk C) (x : C) (t : ℕ) : ℝ := ∑ s ∈ range t, if W.L s = x then 1 else 0

/-- The rise of `r` in the rounds led by `x`. -/
noncomputable def own (W : Walk C) (x : C) (t : ℕ) : ℝ :=
  ∑ s ∈ range t, if W.L s = x then W.r (s + 1) - W.r s else 0

omit [Fintype C] in
lemma led_succ (x : C) (t : ℕ) : led W x (t + 1) = led W x t + if W.L t = x then 1 else 0 :=
  sum_range_succ _ _

omit [Fintype C] in
lemma own_succ (x : C) (t : ℕ) :
    own W x (t + 1) = own W x t + if W.L t = x then W.r (t + 1) - W.r t else 0 :=
  sum_range_succ _ _

lemma led_sum (t : ℕ) : ∑ x, led W x t = t := by
  unfold led; rw [sum_comm]; simp

lemma own_sum (t : ℕ) : ∑ x, own W x t = W.r t - W.r 0 := by
  unfold own; rw [sum_comm]; simp [sum_range_sub W.r]

lemma U_led (x : C) (t : ℕ) : W.U t x = ∑ y, W.m x y * led W y t := by
  unfold led Walk.U
  simp_rw [mul_sum]
  rw [sum_comm]
  simp

variable (hs : W.Skew) (ht : W.Top) {μ : ℝ} (hμ : ∀ x y, |W.m x y| ≤ μ)

omit [Fintype C] in
lemma le_of_step {f : ℕ → ℝ} (h : ∀ j, f j ≤ f (j + 1)) {j j' : ℕ} (hj : j ≤ j') : f j ≤ f j' :=
  monotone_nat_of_le_succ h hj

omit [Fintype C] in
include hs ht hμ in
/-- Half the losses of `x`: what the handicap rises beyond half the rises of `r` in the rounds led
by others is at most a constant for every round led. -/
lemma losses (x : C) (t : ℕ) :
    0 ≤ (W.handicap (t + 1) x - W.handicap t x) -
        ((W.r (t + 1) - W.r t) - (own W x (t + 1) - own W x t)) / 2 ∧
    (W.handicap (t + 1) x - W.handicap t x) -
        ((W.r (t + 1) - W.r t) - (own W x (t + 1) - own W x t)) / 2 ≤
      2 * μ * ((if W.L t = x then 1 else 0) + if W.L (t + 1) = x then 1 else 0) := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ x x)
  have h1 := entryLoss_nonneg ht t x
  have h2 := exitLoss_nonneg ht t x
  have h3 := handicap_rise_le hs ht hμ t x
  have h4 := rise_nonneg hs ht t x
  rw [own_succ]
  simp only [handicap] at h3 ⊢
  have e : W.rise t x = ((W.r (t + 1) - W.r t) - (if W.L t = x then W.r (t + 1) - W.r t else 0)) / 2 := by
    unfold rise
    by_cases h : W.L t = x
    · simp [h]
    · simp [h, Ne.symm h]
  constructor
  · linarith
  · by_cases ha : W.L t = x <;> by_cases hb : W.L (t + 1) = x
    · simp only [ha, hb, ite_true] at e ⊢; linarith
    · simp only [ha, hb, ite_true, ite_false] at e ⊢; linarith
    · simp only [ha, hb, ite_true, ite_false] at e ⊢; linarith
    · have e1 : W.entryLoss t x = 0 := by simp [entryLoss, Ne.symm hb]
      have e2 : W.exitLoss t x = 0 := by simp [exitLoss, Ne.symm ha]
      simp only [ha, hb, ite_false] at e ⊢; linarith

omit [Fintype C] in
include hs ht hμ in
/-- In the rounds that `x` leads, `r` rises by a bounded amount for each lead. -/
lemma own_le (x : C) (t : ℕ) :
    (own W x (t + 1) - own W x t) ≤
      ((if W.L (t + 1) = x then W.m (W.R (t + 1)) x else 0) - if W.L t = x then W.m (W.R t) x else 0)
      + 3 * μ * ((if W.L t = x then 0 else 1) + if W.L (t + 1) = x then 0 else 1) := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ x x)
  have hr := r_rise_le hs ht hμ t
  have h1 := abs_le.1 (hμ (W.R (t + 1)) x)
  have h2 := abs_le.1 (hμ (W.R t) x)
  rw [own_succ]
  by_cases ha : W.L t = x <;> by_cases hb : W.L (t + 1) = x
  · have := LeaderLayers.run_step hs ht t (hb.trans ha.symm)
    rw [ha] at this
    simp only [ha, hb, ite_true]; linarith
  all_goals simp only [ha, hb, ite_true, ite_false]; linarith

omit [Fintype C] in
include hs ht hμ in
lemma deficit_step (x : C) (t : ℕ) : |W.deficit (t + 1) x - W.deficit t x| ≤ 3 * μ := by
  have h1 := identity hs t x
  have h2 := identity hs (t + 1) x
  have hU : W.U (t + 1) x = W.U t x + W.m x (W.L t) := by simp [Walk.U, sum_range_succ]
  have h3 := handicap_mono hs ht t x
  have h4 := handicap_rise_le hs ht hμ t x
  have h5 := abs_le.1 (hμ x (W.L t))
  rw [abs_le]; constructor <;> linarith

omit [Fintype C] in
include hs ht hμ in
/-- A candidate far behind does not lead for a while. -/
lemma led_const (x : C) (t i : ℕ) (h : 3 * μ * i < W.deficit t x) :
    led W x (t + i) = led W x t := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (hμ x x)
  induction i with
  | zero => rfl
  | succ i ih =>
    push_cast at h
    rw [← add_assoc, led_succ, ih (by linarith)]
    have h1 := (abs_le.1 (steps (f := fun j => W.deficit j x) (deficit_step hs ht hμ x) t i)).1
    have : W.L (t + i) ≠ x := fun e => by
      have h2 : W.deficit (t + i) x = 0 := by simp [deficit, e]
      simp only [h2] at h1; linarith
    simp [this]

end Walk

/-! ### The theorem -/

/-- **Proposition 8**: the handicaps grow more slowly than the rounds, uniformly in the start. -/
theorem handicaps_slow {m : C → C → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ W : Walk C, W.m = m → W.Skew → W.Top → ∀ t, T₀ ≤ t → ∀ x,
      W.handicap t x - W.handicap 0 x ≤ ε * t := by
  classical
  by_contra hcon
  push Not at hcon
  choose W hWm hs ht T hT' x₀ hbad using fun k : ℕ => hcon (k + 1)
  have hT : ∀ k, k + 1 ≤ T k := hT'
  have hTpos : ∀ k, (0 : ℝ) < T k := fun k => by exact_mod_cast (Nat.succ_pos k).trans_le (hT k)
  obtain ⟨μ, hμ0, hμ'⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x y, |m x y| ≤ μ :=
    ⟨∑ x, ∑ y, |m x y|, by positivity, fun x y =>
      (single_le_sum (f := fun y => |m x y|) (fun _ _ => abs_nonneg _) (mem_univ y)).trans
        (single_le_sum (f := fun x => ∑ y, |m x y|) (fun _ _ => by positivity) (mem_univ x))⟩
  have hμ : ∀ k x y, |(W k).m x y| ≤ μ := fun k => by rw [hWm k]; exact hμ'
  have hskew : ∀ x y, m x y = -m y x := by rw [← hWm 0]; exact hs 0
  -- the limits
  have La : ∀ x, ∃ f, Lim T (fun k j => (W k).handicap j x - (W k).handicap 0 x) f := fun x =>
    exists_lim hT (K := 3 * μ) (by positivity) (fun k => by simp) fun k j => by
      have h1 := handicap_mono (hs k) (ht k) j x
      have h2 := handicap_rise_le (hs k) (ht k) (hμ k) j x
      rw [abs_le]; constructor <;> linarith
  have Ln : ∀ x, ∃ f, Lim T (fun k j => led (W k) x j) f := fun x =>
    exists_lim hT (K := 1) zero_le_one (fun k => by simp [led]) fun k j => by
      rw [led_succ]; split_ifs <;> simp
  have hr0 : ∀ k j, 0 ≤ (W k).r (j + 1) - (W k).r j := fun k j => by
    linarith [r_mono (hs k) (ht k) j]
  have hr1 : ∀ k j, (W k).r (j + 1) - (W k).r j ≤ 3 * μ := fun k j => by
    linarith [r_rise_le (hs k) (ht k) (hμ k) j]
  have Lp : ∀ x, ∃ f, Lim T (fun k j => own (W k) x j) f := fun x =>
    exists_lim hT (K := 3 * μ) (by positivity) (fun k => by simp [own]) fun k j => by
      rw [own_succ, add_sub_cancel_left, abs_le]
      have := hr0 k j; have := hr1 k j
      split_ifs <;> constructor <;> linarith
  have Ld : ∀ x, ∃ f, Lim T (fun k j => min ((W k).deficit j x) (T k)) f := fun x =>
    exists_lim hT (K := 3 * μ) (by positivity)
      (fun k => by
        rw [abs_of_nonneg (le_min (deficit_nonneg (ht k) _ _) (hTpos k).le)]
        exact min_le_right _ _) fun k j =>
      (abs_min_sub_min_le_max _ _ _ _).trans (by
        simpa [hμ0] using deficit_step (hs k) (ht k) (hμ k) x j)
  choose a La using La
  choose n Ln using Ln
  choose p Lp using Lp
  choose d Ld using Ld
  -- the sums
  have hnsum : ∀ s, 0 ≤ s → ∑ x, n x s = s := fun s hs0 => by
    refine tendsto_nhds_unique (Lim.sum univ Ln s) ?_
    have h1 : Tendsto (fun k => s - 1 / (T k : ℝ)) (hyperfilter ℕ : Filter ℕ) (𝓝 s) := by
      simpa using (inv_tend hT 1).const_sub s
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_) fun k => ?_
    · have := Nat.lt_floor_add_one (s * T k)
      simp only [led_sum]
      rw [le_div_iff₀ (hTpos k), sub_mul, one_div, inv_mul_cancel₀ (hTpos k).ne']; linarith
    · simp only [led_sum]
      rw [div_le_iff₀ (hTpos k)]; exact Nat.floor_le (by have := hTpos k; positivity)
  set e : ℝ → ℝ := fun s => ∑ x, p x s
  have Le : Lim T (fun k j => (W k).r j - (W k).r 0) e := fun s =>
    (Lim.sum univ Lp s).congr fun k => by simp only [own_sum]
  -- monotone combinations
  have Mn : ∀ x, Monotone (n x) := fun x => (Ln x).mono hT (c := 0) fun k j j' hj => by
    rw [add_zero]
    exact le_of_step (f := fun j => led (W k) x j)
      (fun i => by rw [led_succ]; split_ifs <;> simp) hj
  have Ma : ∀ x, Monotone (a x) := fun x => (La x).mono hT (c := 0) fun k j j' hj => by
    have := le_of_step (f := fun j => (W k).handicap j x)
      (fun i => handicap_mono (hs k) (ht k) i x) hj
    linarith
  have Mp : ∀ x, Monotone (p x) := fun x => (Lp x).mono hT (c := 0) fun k j j' hj => by
    rw [add_zero]
    exact le_of_step (f := fun j => own (W k) x j)
      (fun i => by rw [own_succ]; have := hr0 k i; split_ifs <;> linarith) hj
  have Mlow : ∀ x, Monotone fun s => a x s - 1 / 2 * (e s - p x s) := fun x =>
    ((La x).sub ((Le.sub (Lp x)).mul (1 / 2))).mono hT (c := 0) fun k j j' hj => by
      have := le_of_step (f := fun j => (W k).handicap j x - 1 / 2 * ((W k).r j - own (W k) x j))
        (fun i => by have := (losses (hs k) (ht k) (hμ k) x i).1; linarith) hj
      linarith
  have Mup : ∀ x, Monotone fun s => 4 * μ * n x s - (a x s - 1 / 2 * (e s - p x s)) := fun x =>
    (((Ln x).mul (4 * μ)).sub ((La x).sub ((Le.sub (Lp x)).mul (1 / 2)))).mono hT (c := 2 * μ)
      fun k j j' hj => by
      have := le_of_step (f := fun j => 4 * μ * led (W k) x j
          + 2 * μ * (if (W k).L j = x then 1 else 0)
          - ((W k).handicap j x - 1 / 2 * ((W k).r j - own (W k) x j)))
        (fun i => by
          have := (losses (hs k) (ht k) (hμ k) x i).2
          have e1 := led_succ (W := W k) x i
          rw [e1]; linarith) hj
      have h1 : (0 : ℝ) ≤ if (W k).L j = x then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (if (W k).L j' = x then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * μ)
      have h4 := mul_nonneg (by positivity : 0 ≤ 2 * μ) h1
      linarith
  have Mone : ∀ x, Monotone fun s => 6 * μ * ((∑ y, n y s) - n x s) - p x s := fun x =>
    ((((Lim.sum univ Ln).sub (Ln x)).mul (6 * μ)).sub (Lp x)).mono hT (c := 5 * μ)
      fun k j j' hj => by
      simp only [led_sum]
      have := le_of_step (f := fun j => 6 * μ * ((j : ℝ) - led (W k) x j)
          + 3 * μ * (if (W k).L j = x then 0 else 1)
          + (if (W k).L j = x then (W k).m ((W k).R j) x else 0) - own (W k) x j)
        (fun i => by
          have := own_le (hs k) (ht k) (hμ k) x i
          have e1 := led_succ (W := W k) x i
          have e2 : (if (W k).L i = x then (1 : ℝ) else 0) = 1 - if (W k).L i = x then 0 else 1 := by
            split_ifs <;> norm_num
          rw [e1, e2]; push_cast; linarith) hj
      have b : ∀ j, |3 * μ * (if (W k).L j = x then 0 else 1)
          + (if (W k).L j = x then (W k).m ((W k).R j) x else 0) - 3 / 2 * μ| ≤ 5 / 2 * μ := by
        intro j
        have := abs_le.1 (hμ k ((W k).R j) x)
        rw [abs_le]; split_ifs <;> constructor <;> linarith
      linarith [(abs_le.1 (b j)).1, (abs_le.1 (b j')).2]
  -- deficits
  have hd0 : ∀ x s, 0 ≤ d x s := fun x s => ge_of_tendsto' (Ld x s) fun k =>
    div_nonneg (le_min (deficit_nonneg (ht k) _ _) (hTpos k).le) (hTpos k).le
  have hrel : ∀ x, ∃ c, ∀ s, d x s < 1 → a x s = d x s + (∑ y, m x y * n y s) + c := by
    intro x
    by_cases hex : ∃ s₀, d x s₀ < 1
    swap
    · exact ⟨0, fun s h => absurd ⟨s, h⟩ hex⟩
    obtain ⟨s₀, hs₀⟩ := hex
    have LU := Lim.sum univ fun y => (Ln y).mul (m x y)
    -- where the limit is below one, the deficit is not cut off
    have hcut : ∀ s, d x s < 1 → Tendsto (fun k => (W k).deficit ⌊s * T k⌋₊ x / T k)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (d x s)) := fun s h => by
      refine (Ld x s).congr' ?_
      filter_upwards [(Ld x s).eventually (gt_mem_nhds h)] with k hk
      rw [div_lt_one (hTpos k), min_lt_iff] at hk
      rw [min_eq_left (hk.resolve_right (lt_irrefl _)).le]
    have hid : ∀ k j, (W k).handicap j x - (W k).handicap 0 x =
        (W k).deficit j x + (∑ y, m x y * led (W k) y j) - (W k).deficit 0 x := fun k j => by
      have h1 := identity (hs k) j x
      have h2 := identity (hs k) 0 x
      have h3 : (W k).U 0 x = 0 := by simp [Walk.U]
      have h4 := U_led (W := W k) x j
      rw [hWm k] at h4; linarith
    have hstart : Tendsto (fun k => (W k).deficit 0 x / T k) (hyperfilter ℕ : Filter ℕ)
        (𝓝 (d x s₀ + (∑ y, m x y * n y s₀) - a x s₀)) :=
      (((hcut s₀ hs₀).add (LU s₀)).sub (La x s₀)).congr fun k => by
        simp only [hid]; ring
    refine ⟨-(d x s₀ + (∑ y, m x y * n y s₀) - a x s₀), fun s h => ?_⟩
    refine tendsto_nhds_unique (La x s) ?_
    rw [← sub_eq_add_neg]
    exact (((hcut s h).add (LU s)).sub hstart).congr fun k => by simp only [hid]; ring
  have hfar : ∀ x s s', 0 ≤ s → s ≤ s' → 3 * μ * (s' - s) < d x s → n x s' = n x s := by
    intro x s s' hs0 hss h
    refine tendsto_nhds_unique (Ln x s') ((Ln x s).congr' ?_)
    have h1 : Tendsto (fun k => min ((W k).deficit ⌊s * T k⌋₊ x) (T k) / T k - 3 * μ / T k)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (d x s)) := by
      simpa using (Ld x s).sub (inv_tend hT (3 * μ))
    filter_upwards [h1.eventually (lt_mem_nhds h)] with k hk
    have hle : s * T k ≤ s' * T k := mul_le_mul_of_nonneg_right hss (hTpos k).le
    have hf := mul_le_mul_of_nonneg_left (floor_dist hle) (by positivity : 0 ≤ 3 * μ)
    rw [← sub_div, lt_div_iff₀ (hTpos k)] at hk
    have := led_const (hs k) (ht k) (hμ k) x ⌊s * T k⌋₊ (⌊s' * T k⌋₊ - ⌊s * T k⌋₊)
      (by nlinarith [min_le_left ((W k).deficit ⌊s * T k⌋₊ x) (T k : ℝ)])
    rw [Nat.add_sub_cancel' (Nat.floor_mono hle)] at this
    simp only [this]
  -- Lipschitz, so differentiable almost everywhere
  have lipa : ∀ x, LipschitzWith (3 * μ).toNNReal (a x) := fun x =>
    (La x).lip hT (by positivity) fun k j => by
      have h1 := handicap_mono (hs k) (ht k) j x
      have h2 := handicap_rise_le (hs k) (ht k) (hμ k) j x
      rw [abs_le]; constructor <;> linarith
  have Da : ∀ᵐ s : ℝ, ∀ x, DifferentiableAt ℝ (a x) s :=
    ae_all_iff.2 fun x => (Ma x).ae_differentiableAt
  have Dn : ∀ᵐ s : ℝ, ∀ x, DifferentiableAt ℝ (n x) s :=
    ae_all_iff.2 fun x => (Mn x).ae_differentiableAt
  have Dp : ∀ᵐ s : ℝ, ∀ x, DifferentiableAt ℝ (p x) s :=
    ae_all_iff.2 fun x => (Mp x).ae_differentiableAt
  have hzero : ∀ᵐ s : ℝ, 0 < s → ∀ x, HasDerivAt (a x) 0 s := by
    filter_upwards [Da, Dn, Dp] with s ha hn hp hs0 x
    have Hn := fun x => (hn x).hasDerivAt
    have Ha := fun x => (ha x).hasDerivAt
    have Hp := fun x => (hp x).hasDerivAt
    have He : HasDerivAt e (∑ x, deriv (p x) s) s := HasDerivAt.fun_sum fun x _ => Hp x
    have Hsum : HasDerivAt (fun s => ∑ x, n x s) (∑ x, deriv (n x) s) s :=
      HasDerivAt.fun_sum fun x _ => Hn x
    have hsum1 : ∑ x, deriv (n x) s = 1 := by
      refine Hsum.unique ((hasDerivAt_id s).congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds hs0] with u hu
      exact hnsum u hu.le
    have nonneg : ∀ {f : ℝ → ℝ} {f' : ℝ}, Monotone f → HasDerivAt f f' s → 0 ≤ f' :=
      fun hf h => by rw [← h.deriv]; exact hf.deriv_nonneg
    have key := still hskew (K := 6 * μ) (e := ∑ x, deriv (p x) s) (n := fun x => deriv (n x) s)
      (a := fun x => deriv (a x) s) (p := fun x => deriv (p x) s)
      (fun x => nonneg (Mn x) (Hn x)) hsum1 (fun x => nonneg (Ma x) (Ha x))
      (fun x => nonneg (Mp x) (Hp x)) rfl
      (fun x => by
        have := nonneg (Mlow x) ((Ha x).sub ((He.sub (Hp x)).const_mul (1 / 2))); linarith)
      (fun x => by
        have := nonneg (Mup x) (((Hn x).const_mul (4 * μ)).sub
          ((Ha x).sub ((He.sub (Hp x)).const_mul (1 / 2))))
        have h1 := mul_nonneg hμ0 (nonneg (Mn x) (Hn x))
        linarith)
      (fun x => by
        have := nonneg (Mone x) (((Hsum.sub (Hn x)).const_mul (6 * μ)).sub (Hp x))
        rw [hsum1] at this; linarith)
      (fun x hx => by
        -- a candidate that leads a share of the time has deficit zero
        have hdz : d x s = 0 := by
          by_contra hne
          have hpos : 0 < d x s := lt_of_le_of_ne (hd0 x s) (Ne.symm hne)
          have hc : ∀ᶠ u in 𝓝[>] s, n x u = n x s := by
            have : Tendsto (fun u => 3 * μ * (u - s)) (𝓝 s) (𝓝 0) := by
              have : Continuous fun u : ℝ => 3 * μ * (u - s) := by fun_prop
              simpa using this.tendsto s
            filter_upwards [(this.eventually (gt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds,
              self_mem_nhdsWithin] with u hu hsu
            exact hfar x s u hs0.le (le_of_lt hsu) hu
          have h1 : HasDerivWithinAt (n x) 0 (Set.Ioi s) s :=
            (hasDerivWithinAt_const s (Set.Ioi s) (n x s)).congr_of_eventuallyEq hc rfl
          have := (uniqueDiffWithinAt_Ioi s).eq_deriv _ (Hn x).hasDerivWithinAt h1
          linarith
        obtain ⟨c, hc⟩ := hrel x
        have lipd : LipschitzWith (3 * μ).toNNReal (d x) :=
          (Ld x).lip hT (by positivity) fun k j =>
            (abs_min_sub_min_le_max _ _ _ _).trans (by
              simpa [hμ0] using deficit_step (hs k) (ht k) (hμ k) x j)
        have near : ∀ᶠ u in 𝓝 s, d x u < 1 :=
          lipd.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hdz]; exact one_pos))
        have HU : HasDerivAt (fun u => ∑ y, m x y * n y u) (∑ y, m x y * deriv (n y) s) s :=
          HasDerivAt.fun_sum fun y _ => (Hn y).const_mul (m x y)
        have Hd : HasDerivAt (d x) (deriv (a x) s - ∑ y, m x y * deriv (n y) s) s := by
          refine (((Ha x).sub HU).sub_const c).congr_of_eventuallyEq ?_
          filter_upwards [near] with u hu
          simp only [Pi.sub_apply]
          linarith [hc u hu]
        have hmin : IsLocalMin (d x) s :=
          Filter.Eventually.of_forall fun u => by rw [hdz]; exact hd0 x u
        have := hmin.hasDerivAt_eq_zero Hd
        linarith)
    have := Ha x
    rwa [key x] at this
  -- so nothing has risen
  have hconst : ∀ x, a x 1 = a x 0 := by
    intro x
    have hac : AbsolutelyContinuousOnInterval (a x) 0 1 :=
      (lipa x).lipschitzOnWith.absolutelyContinuousOnInterval
    obtain ⟨c, hc⟩ := hac.const_of_ae_hasDerivAt_zero (by
      have h0 : ∀ᵐ s : ℝ, s ≠ 0 := Measure.ae_ne volume 0
      filter_upwards [hzero, h0] with s h h' hmem
      rw [Set.uIcc_of_le zero_le_one] at hmem
      exact h (lt_of_le_of_ne hmem.1 (Ne.symm h')) x)
    rw [hc 1 (by simp), hc 0 (by simp)]
  have ha0 : ∀ x, a x 0 = 0 := fun x =>
    tendsto_nhds_unique (La x 0) (by simp)
  have hlast : ε ≤ ∑ x, a x 1 := by
    refine ge_of_tendsto' (Lim.sum univ La 1) fun k => ?_
    rw [one_mul, Nat.floor_natCast, le_div_iff₀ (hTpos k)]
    refine (hbad k).le.trans ?_
    refine single_le_sum (f := fun x => (W k).handicap (T k) x - (W k).handicap 0 x)
      (fun x _ => ?_) (mem_univ (x₀ k))
    have := le_of_step (f := fun j => (W k).handicap j x)
      (fun i => handicap_mono (hs k) (ht k) i x) (Nat.zero_le (T k))
    linarith
  rw [sum_eq_zero fun x _ => by rw [hconst, ha0]] at hlast
  linarith

/-- The margins against the past leaders grow more slowly than the rounds. -/
theorem margins_vanish {W : Walk C} (hs : W.Skew) (ht : W.Top) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ t, T₀ ≤ t → ∀ x, W.U t x ≤ ε * t := by
  obtain ⟨T₁, h₁⟩ := handicaps_slow (C := C) (m := W.m) (half_pos hε)
  obtain ⟨T₂, h₂⟩ := exists_nat_ge ((∑ x, |W.handicap 0 x - W.Z0 x|) / (ε / 2))
  refine ⟨max T₁ T₂, fun t h x => ?_⟩
  have h3 := h₁ W rfl hs ht t ((le_max_left _ _).trans h) x
  have h4 := identity hs t x
  have h5 := deficit_nonneg ht t x
  have h6 : W.handicap 0 x - W.Z0 x ≤ ∑ x, |W.handicap 0 x - W.Z0 x| :=
    (le_abs_self _).trans (single_le_sum (f := fun x => |W.handicap 0 x - W.Z0 x|)
      (fun _ _ => abs_nonneg _) (mem_univ x))
  have h7 : (T₂ : ℝ) ≤ t := by exact_mod_cast (le_max_right _ _).trans h
  rw [div_le_iff₀ (half_pos hε)] at h₂
  nlinarith

/-- **Convergence**: the frequencies of the leaders come and stay within any distance of the
maximal lotteries, for any margins, any start and any rule for ties. -/
theorem converges {W : Walk C} (hs : W.Skew) (ht : W.Top) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ t, T₀ ≤ t → ∃ π, ClonesMaximal.IsMaxL W.m π ∧
      ∀ y, |LeaderLayers.freq W t y - π y| ≤ ε := by
  have : Nonempty C := ⟨W.L 0⟩
  obtain ⟨p₀, hp₀⟩ := MaximalLotteries.exists_maxL (G := W.m) hs
  obtain ⟨K, hK0, hK⟩ := DistanceToMaximal.hoffman W.m hp₀
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨T₀, h₀⟩ := margins_vanish hs ht (div_pos hε hK1)
  refine ⟨T₀ + 1, fun t h => ?_⟩
  have ht0 : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast ht0
  obtain ⟨h1, h2⟩ := LeaderLayers.freq_lot (W := W) t ht0
  obtain ⟨π, hπ, hd⟩ := hK (LeaderLayers.freq W t) (ε / (K + 1)) h1 h2 (fun b => by
    have h3 := h₀ t (by omega) b
    have e : ∑ a, LeaderLayers.freq W t a * W.m a b = -(W.U t b / t) := by
      rw [U_eq_freq, sum_div, ← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by rw [hs a b]; unfold LeaderLayers.freq; ring
    rw [e, neg_le_neg_iff, div_le_iff₀ htr]; exact h3) (div_pos hε hK1).le
  refine ⟨π, hπ, fun y => (hd y).trans ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hK1]; nlinarith

/-- *Bounds on the Loss from Rankings*, Corollary 3, for any number of candidates and any margins:
in the long run the leaders' lottery loses at most half the number of voters, up to any `ε`. -/
theorem base_all {V : Type*} [Fintype V] {u : V → C → ℝ} (hu0 : ∀ v x, 0 ≤ u v x)
    (hu1 : ∀ v x, u v x ≤ 1) {W : Walk C}
    (hm : ∀ x y, W.m x y = (LossBounds.cnt u x y : ℝ) - LossBounds.cnt u y x) (ht : W.Top)
    {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ t, T₀ ≤ t → ∀ b,
      LossBounds.lossAgainst u (LeaderLayers.freq W t) b ≤ (Fintype.card V : ℝ) / 2 + ε := by
  have hs : W.Skew := fun x y => by rw [hm, hm]; ring
  obtain ⟨T₀, h₀⟩ := margins_vanish hs ht hε
  refine ⟨T₀ + 1, fun t h b => ?_⟩
  have ht0 : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast ht0
  obtain ⟨hp0, hp1⟩ := LeaderLayers.freq_lot (W := W) t ht0
  have h2 := LossBounds.prop2 hu0 hu1 hp0 hp1 b
  have hU : ∑ x, LeaderLayers.freq W t x * ((LossBounds.cnt u b x : ℝ) - LossBounds.cnt u x b) =
      W.U t b / t := by
    rw [U_eq_freq, sum_div]
    exact sum_congr rfl fun x _ => by rw [← hm]; unfold LeaderLayers.freq; ring
  rw [hU] at h2
  have h3 : W.U t b / t ≤ ε := by rw [div_le_iff₀ htr]; exact h₀ t (by omega) b
  have hpb := hp0 b
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h5 : (Fintype.card V : ℝ) * (1 - LeaderLayers.freq W t b) ≤ Fintype.card V := by nlinarith
  linarith

end LeaderConverges
