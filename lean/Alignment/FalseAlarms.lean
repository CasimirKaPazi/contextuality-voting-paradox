/-
  *False Alarms* (`notes/alignment/false-alarms.md`).

  Setting. Members j of a finite group see a proposal; r j ≥ 0 are the odds of
  their regard for those outside. It takes h of them to stop it. A taking
  yields κ times what it costs its target, stopping a good proposal κ' times
  what it costs those who would have had it, and either yield can be divided
  among the members who are needed.

  * `alarm_iff`: a false alarm finds h members who speak exactly when the odds
    of some h members add up to at most κ'. The same for a taking and the
    n + 1 − h who have to be silent is `SilentWitnesses.quorum_iff`.
  * `barred_iff` (Proposition 1): with m, m' the least numbers of members
    whose odds are certain to add up to more than κ, κ', both are barred at h
    exactly when m' ≤ h and h + m ≤ n + 1.
  * `most_care`: then fewer than half of the members have no regard.
  * `chance_le` (Proposition 2): with independent answers, k of them needed,
    each bought at the share b j with chance at most F (b j), the chance that
    enough are bought is at most exp (−2 n t²), t = k/n − κ/(e n) − F e.
  * `value_iff` (Proposition 3): one voice stops; after a stop the talk ends
    with chance 1 − d in the fallback f, and otherwise a new proposer is drawn
    with chances q. The values are f j + q j (T − ∑ f), where T is the most
    that a proposal can be worth to the members together.
  * `no_taking`: with R > κ every proposal made then takes nothing.
-/

module

public import Mathlib
public import Alignment.SilentWitnesses

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace FalseAlarms

variable {J : Type*}

/-- Some k members can be won with a yield of x for each unit lost. -/
def Won (r : J → ℝ) (x : ℝ) (k : ℕ) : Prop := ∃ S : Finset J, S.card = k ∧ ∑ j ∈ S, r j ≤ x

/-- Stopping costs others c > 0 and yields κ' c, divided among h who speak. -/
theorem alarm_iff {a : J → ℝ} (ha : ∀ j, a j < 1) {c : ℝ} (hc : 0 < c) (κ' : ℝ) {h : ℕ}
    (hh : 0 < h) :
    (∃ S : Finset J, S.card = h ∧ ∃ b : J → ℝ, ∑ j ∈ S, b j = κ' * c ∧
      ∀ j ∈ S, 0 ≤ (1 - a j) * b j - a j * c) ↔
      Won (fun j => SilentWitnesses.odds (a j)) κ' h := by
  unfold Won
  rw [← SilentWitnesses.quorum_iff (fun _ => 0) 0 κ' hc ha hh]
  refine exists_congr fun S => and_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun _ => forall₂_congr fun j _ => ?_
  unfold SilentWitnesses.Silent
  constructor <;> intro h <;> linarith

lemma won_mono {r : J → ℝ} (hr : ∀ j, 0 ≤ r j) {x : ℝ} {k l : ℕ} (hkl : k ≤ l)
    (h : Won r x l) : Won r x k := by
  obtain ⟨S, hS, hs⟩ := h
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (hS ▸ hkl)
  exact ⟨T, hc, (sum_le_sum_of_subset_of_nonneg hT fun j _ _ => hr j).trans hs⟩

/-- **Proposition 1.** -/
theorem barred_iff [Fintype J] {r : J → ℝ} (hr : ∀ j, 0 ≤ r j) {κ κ' : ℝ} {m m' : ℕ}
    (hm : IsLeast {k | ¬ Won r κ k} m) (hm' : IsLeast {k | ¬ Won r κ' k} m') {h : ℕ}
    (hh : h ≤ Fintype.card J) :
    (¬ Won r κ (Fintype.card J + 1 - h) ∧ ¬ Won r κ' h) ↔
      m' ≤ h ∧ h + m ≤ Fintype.card J + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have := hm.2 h1
    exact ⟨hm'.2 h2, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun w => hm.1 (won_mono hr (by omega) w), fun w => hm'.1 (won_mono hr h1 w)⟩

/-- The least numbers exist: more members than there are cannot be won. -/
lemma least_exists [Fintype J] (r : J → ℝ) (x : ℝ) : ∃ m, IsLeast {k | ¬ Won r x k} m := by
  classical
  have : ∃ k, ¬ Won r x k := ⟨Fintype.card J + 1, by
    rintro ⟨S, hS, _⟩
    have := S.card_le_univ
    omega⟩
  exact ⟨Nat.find this, Nat.find_spec this, fun k hk => Nat.find_min' this hk⟩

/-- Those without regard are fewer than half. -/
theorem most_care [Fintype J] {r : J → ℝ} {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (hr : ∀ j, 0 ≤ r j) {h : ℕ} (hh : h ≤ Fintype.card J)
    (h1 : ¬ Won r κ (Fintype.card J + 1 - h)) (h2 : ¬ Won r κ' h)
    {Z : Finset J} (hZ : ∀ j ∈ Z, r j = 0) : 2 * Z.card < Fintype.card J := by
  have w : ∀ x : ℝ, 0 ≤ x → Won r x Z.card := fun x hx => ⟨Z, rfl, by rwa [sum_eq_zero hZ]⟩
  have a : Z.card < Fintype.card J + 1 - h := by
    by_contra c; exact h1 (won_mono hr (not_lt.1 c) (w κ hκ))
  have b : Z.card < h := by
    by_contra c; exact h2 (won_mono hr (not_lt.1 c) (w κ' hκ'))
  omega

/-- **Proposition 2.** `X j` is 1 if member j is won and 0 if not. -/
theorem chance_le [Fintype J] [Nonempty J] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : J → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (h01 : ∀ j ω, X j ω ∈ Set.Icc (0 : ℝ) 1) (hi : iIndepFun X μ)
    {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x) {κ : ℝ} {b : J → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hs : ∑ j, b j ≤ κ) (hw : ∀ j, μ[X j] ≤ F (b j)) {e : ℝ} (he : 0 < e) {k t : ℝ}
    (ht : 0 ≤ t) (hk : Fintype.card J * (F e + t) + κ / e ≤ k) :
    μ.real {ω | k ≤ ∑ j, X j ω} ≤ Real.exp (-2 * Fintype.card J * t ^ 2) := by
  classical
  set n := Fintype.card J
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hle1 : ∀ j, μ[X j] ≤ 1 := fun j => by
    have : μ[X j] ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => (h01 j ω).1) (integrable_const _)
      (Filter.Eventually.of_forall fun ω => (h01 j ω).2)
    simpa using this
  -- those offered more than e are at most κ / e
  have hm : ∑ j, μ[X j] ≤ n * F e + κ / e := by
    have : ∀ j, μ[X j] ≤ F e + b j / e := fun j => by
      by_cases c : b j ≤ e
      · exact ((hw j).trans (hF c)).trans (le_add_of_nonneg_right (div_nonneg (hb j) he.le))
      · have : 1 ≤ b j / e := by rw [le_div_iff₀ he]; linarith
        linarith [hle1 j, h0 e]
    calc ∑ j, μ[X j] ≤ ∑ j, (F e + b j / e) := sum_le_sum fun j _ => this j
      _ = n * F e + (∑ j, b j) / e := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_div]
      _ ≤ _ := by gcongr
  have hsub : ∀ j ∈ (univ : Finset J),
      HasSubgaussianMGF (fun ω => X j ω - μ[X j]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := fun j _ =>
    hasSubgaussianMGF_of_mem_Icc (hX j).aemeasurable (Filter.Eventually.of_forall (h01 j))
  have hi' : iIndepFun (fun j ω => X j ω - μ[X j]) μ :=
    hi.comp (fun j (x : ℝ) => x - ∫ ω, X j ω ∂μ) fun j => measurable_id.sub_const _
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi' hsub (ε := n * t) (by positivity)
  refine (measureReal_mono fun ω hω => ?_).trans (H.trans (le_of_eq ?_))
  · simp only [Set.mem_ofPred_eq, sum_sub_distrib] at hω ⊢
    linarith
  · congr 1
    simp only [sub_zero, nnNorm_one, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    change -(↑n * t) ^ 2 / (2 * (↑n * (1 / 2) ^ 2)) = _
    field_simp

/-! ### One voice, and what stands if nothing is agreed -/

section Rounds

variable [Fintype J]

/-- A proposal: parts b of what there is, S and the yield of a taking l ≤ L. -/
structure Offer (J : Type*) [Fintype J] (S κ L : ℝ) where
  b : J → ℝ
  l : ℝ
  nonneg : 0 ≤ l
  le : l ≤ L
  total : ∑ j, b j = S + κ * l

/-- What the proposal is worth to member j, in units of its own part. -/
def Offer.worth {S κ L : ℝ} (o : Offer J S κ L) (r : J → ℝ) (j : J) : ℝ := o.b j - r j * o.l

/-- What a stop is worth to j: the fallback, or going on. -/
def stop (f V : J → ℝ) (d : ℝ) (j : J) : ℝ := (1 - d) * f j + d * V j

/-- Nobody stops the proposal. -/
def Stands {S κ L : ℝ} (r c : J → ℝ) (o : Offer J S κ L) : Prop := ∀ j, c j ≤ o.worth r j

/-- u is what follows when i proposes: a best proposal among those that stand,
or a stop, if none that stands is better for i. -/
def Follows (S κ L : ℝ) (r c : J → ℝ) (i : J) (u : J → ℝ) : Prop :=
  (∃ o : Offer J S κ L, Stands r c o ∧ u = o.worth r ∧
    ∀ o' : Offer J S κ L, Stands r c o' → o'.worth r i ≤ u i) ∨
  (u = c ∧ ∀ o' : Offer J S κ L, Stands r c o' → o'.worth r i ≤ c i)

/-- V are the values of play that is the same in every round. -/
def Value (S κ L : ℝ) (r f q : J → ℝ) (d : ℝ) (V : J → ℝ) : Prop :=
  ∃ u : J → J → ℝ, (∀ i, Follows S κ L r (stop f V d) i (u i)) ∧ ∀ j, V j = ∑ i, q i * u i j

lemma sum_worth {S κ L : ℝ} (o : Offer J S κ L) (r : J → ℝ) :
    ∑ j, o.worth r j = S + (κ - ∑ j, r j) * o.l := by
  unfold Offer.worth
  rw [sum_sub_distrib, o.total, ← sum_mul]; ring

variable [DecidableEq J]

/-- The proposer keeps what the others do not need. -/
def best (S κ L l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ L) (r c : J → ℝ) (i : J) : Offer J S κ L where
  b j := c j + r j * l + if j = i then S + (κ - ∑ j, r j) * l - ∑ j, c j else 0
  l := l
  nonneg := h0
  le := h1
  total := by
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i), ← sum_mul]
    ring

lemma best_worth {S κ L l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ L) (r c : J → ℝ) (i j : J) :
    (best S κ L l h0 h1 r c i).worth r j =
      c j + if j = i then S + (κ - ∑ j, r j) * l - ∑ j, c j else 0 := by
  unfold Offer.worth best
  ring

/-- With T the most a proposal is worth to all, reached at l₀, and more than
stopping, what follows is that the others get what a stop is worth to them. -/
lemma follows_iff {S κ L T l₀ : ℝ} (r c : J → ℝ) (h0 : 0 ≤ l₀) (h1 : l₀ ≤ L)
    (hT : S + (κ - ∑ j, r j) * l₀ = T)
    (hmax : ∀ l, 0 ≤ l → l ≤ L → S + (κ - ∑ j, r j) * l ≤ T) (hc : ∑ j, c j < T) (i : J)
    (u : J → ℝ) : Follows S κ L r c i u ↔ ∀ j, u j = c j + if j = i then T - ∑ j, c j else 0 := by
  have hb : Stands r c (best S κ L l₀ h0 h1 r c i) := fun j => by
    rw [best_worth, hT]; split_ifs <;> linarith
  have hbi : (best S κ L l₀ h0 h1 r c i).worth r i = c i + (T - ∑ j, c j) := by
    rw [best_worth, hT, ite_eq_left rfl]
  -- no proposal that stands gives i more
  have top : ∀ o : Offer J S κ L, Stands r c o → ∀ j,
      o.worth r j - c j + (if j = i then 0 else o.worth r i - c i) ≤ T - ∑ j, c j := by
    intro o ho j
    have e : ∑ j, (o.worth r j - c j) ≤ T - ∑ j, c j := by
      rw [sum_sub_distrib, sum_worth]; linarith [hmax o.l o.nonneg o.le]
    have nn : ∀ j ∈ univ, 0 ≤ o.worth r j - c j := fun j _ => by linarith [ho j]
    split_ifs with h
    · linarith [single_le_sum nn (mem_univ j)]
    · have := sum_le_sum_of_subset_of_nonneg (subset_univ {j, i}) fun k _ _ => nn k (mem_univ k)
      rw [sum_pair h] at this
      linarith
  constructor
  · rintro (⟨o, ho, rfl, hbest⟩ | ⟨rfl, hbest⟩) j
    · have h2 := hbest _ hb
      rw [hbi] at h2
      have h3 := top o ho j
      have h4 := ho j
      split_ifs at h3 ⊢ with h
      · subst h; linarith
      · linarith
    · have := hbest _ hb
      rw [hbi] at this
      linarith
  · intro hu
    refine Or.inl ⟨best S κ L l₀ h0 h1 r c i, hb, ?_, fun o ho => ?_⟩
    · funext j; rw [hu, best_worth, hT]
    · have := top o ho i
      rw [ite_eq_left rfl] at this
      rw [hu, ite_eq_left rfl]; linarith

/-- **Proposition 3.** -/
theorem value_iff {S κ L T l₀ d : ℝ} {r f q : J → ℝ} (h0 : 0 ≤ l₀) (h1 : l₀ ≤ L)
    (hT : S + (κ - ∑ j, r j) * l₀ = T)
    (hmax : ∀ l, 0 ≤ l → l ≤ L → S + (κ - ∑ j, r j) * l ≤ T)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hd0 : 0 ≤ d) (hd : d < 1) (hf : ∑ j, f j < T)
    (V : J → ℝ) : Value S κ L r f q d V ↔ ∀ j, V j = f j + q j * (T - ∑ j, f j) := by
  have hsc : ∑ j, stop f V d j = (1 - d) * ∑ j, f j + d * ∑ j, V j := by
    unfold stop; rw [sum_add_distrib, mul_sum, mul_sum]
  have collapse : ∀ (c : J → ℝ) (x : ℝ) (j : J),
      ∑ i, q i * (c j + if j = i then x else 0) = c j + q j * x := fun c x j => by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hq1, one_mul, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true]
  constructor
  · rintro ⟨u, hu, hV⟩
    have hc : ∑ j, stop f V d j < T := by
      by_contra hcon
      rw [not_lt] at hcon
      have hui : ∀ i, ∑ j, u i j ≤ ∑ j, stop f V d j := fun i => by
        rcases hu i with ⟨o, _, e, _⟩ | ⟨e, _⟩
        · rw [e, sum_worth]; exact (hmax _ o.nonneg o.le).trans hcon
        · rw [e]
      have : ∑ j, V j ≤ ∑ j, stop f V d j := by
        calc ∑ j, V j = ∑ i, q i * ∑ j, u i j := by
              simp_rw [hV, mul_sum]; exact sum_comm
          _ ≤ ∑ i, q i * ∑ j, stop f V d j :=
              sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hui i) (hq i)
          _ = _ := by rw [← sum_mul, hq1, one_mul]
      rw [hsc] at this hcon
      nlinarith
    have hV' : ∀ j, V j = stop f V d j + q j * (T - ∑ j, stop f V d j) := fun j => by
      rw [hV j, ← collapse]
      exact sum_congr rfl fun i _ => by
        rw [(follows_iff r _ h0 h1 hT hmax hc i _).1 (hu i) j]
    have hs : ∑ j, V j = T := by
      have : ∑ j, V j = ∑ j, (stop f V d j + q j * (T - ∑ j, stop f V d j)) :=
        sum_congr rfl fun j _ => hV' j
      rw [sum_add_distrib, ← sum_mul, hq1] at this
      linarith
    intro j
    have := hV' j
    rw [hsc, hs] at this
    unfold stop at this
    have h1d : (1 - d) ≠ 0 := by linarith
    apply mul_left_cancel₀ h1d
    linarith
  · intro hV
    have hs : ∑ j, V j = T := by
      rw [sum_congr rfl fun j _ => hV j, sum_add_distrib, ← sum_mul, hq1]; ring
    have hc : ∑ j, stop f V d j < T := by rw [hsc, hs]; nlinarith
    refine ⟨fun i j => stop f V d j + if j = i then T - ∑ j, stop f V d j else 0,
      fun i => (follows_iff r _ h0 h1 hT hmax hc i _).2 fun j => rfl, fun j => ?_⟩
    rw [collapse, hsc, hs]
    unfold stop
    rw [hV j]; ring

/-- Regard above the yield: the values are those without any taking. -/
theorem value_of_regard {S κ L d : ℝ} {r f q : J → ℝ} (hL : 0 ≤ L) (hR : κ < ∑ j, r j)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hd0 : 0 ≤ d) (hd : d < 1) (hf : ∑ j, f j < S)
    (V : J → ℝ) : Value S κ L r f q d V ↔ ∀ j, V j = f j + q j * (S - ∑ j, f j) :=
  value_iff (l₀ := 0) le_rfl hL (by ring) (fun l h _ => by nlinarith) hq hq1 hd0 hd hf V

/-- Regard below the yield: all that can be taken is counted in. -/
theorem value_of_disregard {S κ L d : ℝ} {r f q : J → ℝ} (hL : 0 ≤ L) (hR : ∑ j, r j ≤ κ)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hd0 : 0 ≤ d) (hd : d < 1)
    (hf : ∑ j, f j < S + (κ - ∑ j, r j) * L) (V : J → ℝ) :
    Value S κ L r f q d V ↔
      ∀ j, V j = f j + q j * (S + (κ - ∑ j, r j) * L - ∑ j, f j) :=
  value_iff (l₀ := L) hL le_rfl rfl
    (fun l _ h => by nlinarith) hq hq1 hd0 hd hf V

/-- A best proposal takes nothing where regard is above the yield, whatever
the others need: what is taken lowers what the proposer keeps. -/
theorem no_taking {S κ L : ℝ} (hR : κ < ∑ j, r j) {c : J → ℝ} (i : J)
    (o : Offer J S κ L) (ho : Stands r c o)
    (hbest : ∀ o' : Offer J S κ L, Stands r c o' → o'.worth r i ≤ o.worth r i) : o.l = 0 := by
  by_contra hne
  have hl : 0 < o.l := lt_of_le_of_ne o.nonneg (Ne.symm hne)
  have hL : 0 ≤ L := o.nonneg.trans o.le
  have nn : ∀ j ∈ univ, 0 ≤ o.worth r j - c j := fun j _ => by linarith [ho j]
  have e : o.worth r i - c i ≤ S + (κ - ∑ j, r j) * o.l - ∑ j, c j := by
    rw [← sum_worth, ← sum_sub_distrib]
    exact single_le_sum nn (mem_univ i)
  have p : 0 < (∑ j, r j - κ) * o.l := mul_pos (by linarith) hl
  have h := hbest (best S κ L 0 le_rfl hL r c i) fun j => by
    rw [best_worth]
    split_ifs
    · linarith [ho i]
    · linarith
  rw [best_worth, ite_eq_left rfl] at h
  linarith

end Rounds

end FalseAlarms
