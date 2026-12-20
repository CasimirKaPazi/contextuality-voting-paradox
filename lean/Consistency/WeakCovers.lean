/-
  Weak compatibility and covers of the factor graph: *Covers and Division*
  (`notes/consistency/covers-and-division.md`, Section 3, "Weak compatibility", and the lemma on the
  presentation by overlaps), in the frame of `Scenarios.lean` and with the covers of
  `OverlapCovers.lean`.

  The factor graph has a node for every context and for every variable, and an edge from a context to each
  of its variables. A section of a k-fold cover (`IsWeakSection`) gives every copy of a context an
  admissible value and every copy of a variable a value, in agreement along the edges.

  * `descent_weak`: the descent of a section is a weakly compatible family.
  * `exists_weak_section`: a weakly compatible family with probabilities in k-ths is the descent of a
    section of a k-fold cover.
  * `weak_mixture`: every weakly compatible family is a mixture of such descents, all with the same number
    of copies, by `RationalPolytope.mem_convexHull_rat` as in `OverlapMixtures.lean`.
  * `weak_model_iff`: so a scenario has a weakly compatible family exactly when some finite cover of its
    factor graph has a section.
  * `one_fold` and `nodes`: the lemma on the presentation by overlaps, written out on the edges of the
    graph. Admissible values for the contexts that agree along the edges with values for the overlaps are
    the restrictions of a global section; and lotteries for the contexts are compatible exactly when there
    are lotteries for the overlaps to which they restrict along the edges.
-/
module

public import Mathlib
public import Consistency.OverlapMixtures

@[expose] public section

open Finset Scenarios OverlapCovers OverlapMixtures

namespace WeakCovers

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

/-! ### Sections of covers of the factor graph -/

/-- A section of a cover of the factor graph; the variable v is the node {v}. -/
def IsWeakSection (S : Scenario V O) {k : ℕ} (X : Cover V k) (val ov : Finset V → Fin k → Loc V O) :
    Prop :=
  (∀ c ∈ S.ctx, ∀ i, S.adm c (val c i) ∧ ∃ f, val c i = ofGlobal c f) ∧
  ∀ c ∈ S.ctx, ∀ v ∈ c, ∀ i, restr {v} (val c i) = ov {v} (X c {v} i)

/-- **Descents are weakly compatible.** -/
theorem descent_weak {S : Scenario V O} {k : ℕ} [NeZero k] {X : Cover V k}
    {val ov : Finset V → Fin k → Loc V O} (h : IsWeakSection S X val ov) :
    WeakModel S (descent k val) where
  nonneg c ρ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total c _ := sum_descent k val c
  supp c hc ρ hρ := by
    obtain ⟨i, hi⟩ : ∃ i, val c i = ρ := by
      by_contra hn
      push Not at hn
      apply hρ
      simp [descent, filter_false_of_mem (fun i _ => hn i)]
    rw [← hi]
    exact h.1 c hc i
  compat c hc c' hc' v hv τ := by
    have key : ∀ d ∈ S.ctx, v ∈ d → #(univ.filter fun i => restr {v} (val d i) = τ) =
        #(univ.filter fun j => ov {v} j = τ) := fun d hd hvd => by
      simp_rw [h.2 d hd v hvd]
      exact card_equiv (X d {v}) (fun i => by simp)
    rw [marg_descent, marg_descent, key c hc (mem_inter.1 hv).1, key c' hc' (mem_inter.1 hv).2]

/-- **A weakly compatible family in k-ths is a descent.** -/
theorem exists_weak_section {S : Scenario V O} {k : ℕ} [NeZero k] {e : Finset V → Loc V O → ℝ}
    (he : WeakModel S e) (hk : ∀ c ∈ S.ctx, ∀ ρ, ∃ m : ℕ, e c ρ * k = m) :
    ∃ X : Cover V k, ∃ val ov : Finset V → Fin k → Loc V O,
      IsWeakSection S X val ov ∧ ∀ c ∈ S.ctx, ∀ ρ, descent k val c ρ = e c ρ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hval : ∀ c, ∃ L : Fin k → Loc V O,
      c ∈ S.ctx → ∀ ρ, (#(univ.filter (fun i => L i = ρ)) : ℝ) = e c ρ * k := by
    intro c
    by_cases hc : c ∈ S.ctx
    · choose n hn using hk c hc
      obtain ⟨L, hL⟩ := exists_list n (k := k) (by
        have : ((∑ ρ, n ρ : ℕ) : ℝ) = k := by
          push_cast
          simp_rw [← hn, ← sum_mul, he.total c hc, one_mul]
        exact_mod_cast this)
      exact ⟨L, fun _ ρ => by rw [hL, hn]⟩
    · exact ⟨fun _ _ => none, fun h => absurd h hc⟩
  choose val hval using hval
  have hdesc : ∀ c ∈ S.ctx, ∀ ρ, descent k val c ρ = e c ρ := by
    intro c hc ρ
    rw [descent, hval c hc, mul_div_cancel_right₀ _ hk0]
  have hcount : ∀ c ∈ S.ctx, ∀ T τ,
      (#(univ.filter (fun i => restr T (val c i) = τ)) : ℝ) = marg (e c) T τ * k := by
    intro c hc T τ
    have : marg (e c) T τ = marg (descent k val c) T τ := by
      unfold marg
      exact sum_congr rfl (fun ρ _ => (hdesc c hc ρ).symm)
    rw [this, marg_descent, div_mul_cancel₀ _ hk0]
  -- for every variable of a context, a context with it
  have hsel : ∀ v : V, ∃ d, ∀ c ∈ S.ctx, v ∈ c → d ∈ S.ctx ∧ v ∈ d := fun v => by
    by_cases h : ∃ c ∈ S.ctx, v ∈ c
    · obtain ⟨d, hd, hv⟩ := h; exact ⟨d, fun _ _ _ => ⟨hd, hv⟩⟩
    · exact ⟨∅, fun c hc hv => absurd ⟨c, hc, hv⟩ h⟩
  choose sel hsel using hsel
  have hov : ∃ ov : Finset V → Fin k → Loc V O, ∀ v, ov {v} = fun j => restr {v} (val (sel v) j) := by
    refine ⟨fun F j => if h : ∃ v, F = {v} then restr F (val (sel h.choose) j) else fun _ => none,
      fun v => funext fun j => ?_⟩
    have h : ∃ w, ({v} : Finset V) = {w} := ⟨v, rfl⟩
    dsimp only
    rw [dite_eq_left h, ← singleton_injective h.choose_spec]
  obtain ⟨ov, hov⟩ := hov
  have hX : ∀ c F, ∃ π : Equiv.Perm (Fin k), ∀ v, F = {v} → c ∈ S.ctx → v ∈ c →
      ∀ i, restr F (val c i) = ov F (π i) := by
    intro c F
    by_cases hall : ∃ v, F = {v} ∧ c ∈ S.ctx ∧ v ∈ c
    · obtain ⟨v, rfl, hc, hv⟩ := hall
      obtain ⟨hs, hvs⟩ := hsel v c hc hv
      obtain ⟨π, hπ⟩ := exists_perm (fun i => restr {v} (val c i)) (ov {v}) (fun τ => by
        apply Nat.cast_injective (R := ℝ)
        simp only [hov]
        rw [hcount c hc, hcount _ hs, he.compat c hc _ hs v (mem_inter.2 ⟨hv, hvs⟩) τ])
      exact ⟨π, fun _ _ _ _ i => (hπ i).symm⟩
    · exact ⟨1, fun v h1 h2 h3 => absurd ⟨v, h1, h2, h3⟩ hall⟩
  choose X hX using hX
  refine ⟨X, val, ov, ⟨fun c hc i => ?_, fun c hc v hv i => hX c {v} v rfl hc hv i⟩, hdesc⟩
  refine he.supp c hc _ ?_
  rw [← hdesc c hc]
  have : 0 < #(univ.filter (fun j => val c j = val c i)) := card_pos.mpr ⟨i, by simp⟩
  exact div_ne_zero (by exact_mod_cast this.ne') hk0

/-! ### The polytope of weakly compatible families -/

/-- The equations: a total for each context, one for each pair of contexts, variable and value, and one for
each coordinate, forcing zero where the assignment is not allowed. -/
abbrev Eqn (S : Scenario V O) := S.ctx ⊕ (S.ctx × S.ctx × V × Loc V O) ⊕ Coord S

open Classical in
/-- The coefficients of the equations. -/
noncomputable def weakA (S : Scenario V O) : Eqn S → Coord S → ℚ
  | .inl c, p => if p.1 = c then 1 else 0
  | .inr (.inl (c, c', v, τ)), p => if v ∈ (c : Finset V) ∩ c' then
      (if p.1 = c ∧ restr {v} p.2 = τ then 1 else 0) - (if p.1 = c' ∧ restr {v} p.2 = τ then 1 else 0)
      else 0
  | .inr (.inr q), p => if p = q ∧ Bad S q.1 q.2 then 1 else 0

/-- The right-hand sides. -/
def weakB (S : Scenario V O) : Eqn S → ℚ
  | .inl _ => 1
  | .inr _ => 0

lemma sum_inl (S : Scenario V O) (x : Coord S → ℝ) (c : S.ctx) :
    ∑ p, (weakA S (.inl c) p : ℝ) * x p = ∑ ρ, x (c, ρ) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp [weakA]
  · intro b _ hb; simp [weakA, hb]
  · simp

lemma sum_compat (S : Scenario V O) (x : Coord S → ℝ) (c c' : S.ctx) (v : V) (τ : Loc V O) :
    ∑ p, (weakA S (.inr (.inl (c, c', v, τ))) p : ℝ) * x p = if v ∈ (c : Finset V) ∩ c' then
      marg (fun ρ => x (c, ρ)) {v} τ - marg (fun ρ => x (c', ρ)) {v} τ else 0 := by
  classical
  by_cases hv : v ∈ (c : Finset V) ∩ c'
  · rw [ite_eq_left hv, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [marg, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hr : restr {v} ρ = τ
    · simp only [weakA, hv, ite_true, hr, and_true, Rat.cast_sub, cast_ite01, sub_mul, ite_mul,
        one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [weakA, hr]
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [weakA, hv, ite_false, Rat.cast_zero, zero_mul]

open Classical in
lemma sum_bad (S : Scenario V O) (x : Coord S → ℝ) (q : Coord S) :
    ∑ p, (weakA S (.inr (.inr q)) p : ℝ) * x p = if Bad S q.1 q.2 then x q else 0 := by
  rw [Finset.sum_eq_single q (fun p _ hp => by simp [weakA, hp]) (by simp)]
  by_cases hb : Bad S q.1 q.2 <;> simp [weakA, hb]

/-- A point of the polytope is a weakly compatible family. -/
theorem weak_of_mem (S : Scenario V O) (x : Coord S → ℝ)
    (hx : x ∈ RationalPolytope.poly (weakA S) (weakB S)) : WeakModel S (toModel S x) where
  nonneg c ρ := by unfold toModel; split_ifs <;> simp [hx.1]
  total c hc := by
    have := hx.2 (.inl ⟨c, hc⟩)
    rw [sum_inl] at this
    simpa [toModel, hc, weakB] using this
  supp c hc ρ hρ := by
    classical
    by_contra hb
    have hb' : Bad S c ρ := hb
    have := hx.2 (.inr (.inr (⟨c, hc⟩, ρ)))
    rw [sum_bad] at this
    simp only [hb', ite_true, weakB, Rat.cast_zero] at this
    exact hρ (by simp [toModel, hc, this])
  compat c hc c' hc' v hv τ := by
    have := hx.2 (.inr (.inl (⟨c, hc⟩, ⟨c', hc'⟩, v, τ)))
    rw [sum_compat, ite_eq_left hv] at this
    simp only [weakB, Rat.cast_zero, sub_eq_zero] at this
    have e1 : toModel S x c = fun ρ => x (⟨c, hc⟩, ρ) := funext fun ρ => by simp [toModel, hc]
    have e2 : toModel S x c' = fun ρ => x (⟨c', hc'⟩, ρ) := funext fun ρ => by simp [toModel, hc']
    rw [e1, e2]
    exact this

/-- A weakly compatible family is a point of the polytope. -/
theorem mem_of_weak (S : Scenario V O) {e : Finset V → Loc V O → ℝ} (he : WeakModel S e) :
    ofModel S e ∈ RationalPolytope.poly (weakA S) (weakB S) := by
  classical
  refine ⟨fun p => he.nonneg _ _, ?_⟩
  rintro (c | ⟨c, c', v, τ⟩ | q)
  · rw [sum_inl]; simpa [ofModel, weakB] using he.total c c.2
  · rw [sum_compat]
    split_ifs with hv
    · simpa [ofModel, weakB, sub_eq_zero] using he.compat c c.2 c' c'.2 v hv τ
    · simp [weakB]
  · rw [sum_bad]
    split_ifs with hb
    · show e q.1 q.2 = ((0 : ℚ) : ℝ)
      by_contra h0
      push_cast at h0
      exact hb (he.supp q.1 q.1.2 q.2 h0)
    · simp [weakB]

/-- **Every weakly compatible family is a mixture of descents** of sections of finite covers of the factor
graph, all with the same number k of copies. -/
theorem weak_mixture (S : Scenario V O) {e : Finset V → Loc V O → ℝ} (he : WeakModel S e) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (k : ℕ) (_ : NeZero k)
      (X : J → Cover V k) (val ov : J → Finset V → Fin k → Loc V O),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, IsWeakSection S (X j) (val j) (ov j)) ∧
      ∀ c ∈ S.ctx, ∀ ρ, e c ρ = ∑ j, w j * descent k (val j) c ρ := by
  classical
  have hrec : ∀ d : Coord S → ℝ, (∀ q, ∑ p, (weakA S q p : ℝ) * d p = 0) → (∀ p, 0 ≤ d p) →
      d = 0 := fun d hd h0 => by
    funext ⟨c, ρ⟩
    have := hd (.inl c)
    rw [sum_inl] at this
    exact (Finset.sum_eq_zero_iff_of_nonneg fun ρ _ => h0 (c, ρ)).1 this ρ (Finset.mem_univ _)
  have hx := RationalPolytope.mem_convexHull_rat (weakA S) (weakB S) hrec (ofModel S e)
    (mem_of_weak S he)
  obtain ⟨J, hJ, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hrat : ∀ j p, ∃ r : ℚ, 0 ≤ r ∧ z j p = r := fun j p => by
    obtain ⟨r, hr⟩ := (hz j).2 p
    exact ⟨r, by have := (hz j).1.1 p; rw [hr] at this; exact_mod_cast this, hr⟩
  choose r hr0 hr using hrat
  obtain ⟨k, hk, hkm⟩ := common_denominator (fun q : J × Coord S => r q.1 q.2)
    (fun q => hr0 q.1 q.2)
  have : NeZero k := ⟨hk.ne'⟩
  have hsec : ∀ j, ∃ X : Cover V k, ∃ val ov : Finset V → Fin k → Loc V O,
      IsWeakSection S X val ov ∧ ∀ c ∈ S.ctx, ∀ ρ, descent k val c ρ = toModel S (z j) c ρ :=
    fun j => exists_weak_section (weak_of_mem S (z j) (hz j).1) fun c hc ρ => by
      obtain ⟨m, hm⟩ := hkm (j, (⟨c, hc⟩, ρ))
      exact ⟨m, by simp only [toModel, hc, dite_true, hr]; exact hm⟩
  choose X val ov hXs hXd using hsec
  refine ⟨J, hJ, w, k, this, X, val, ov, hw0, hw1, hXs, fun c hc ρ => ?_⟩
  have h1 := congrFun hsum (⟨c, hc⟩, ρ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofModel] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun j _ => by rw [hXd j c hc ρ]; simp [toModel, hc]

/-- **Weakly compatible families and covers of the factor graph.** -/
theorem weak_model_iff (S : Scenario V O) : (∃ e, WeakModel S e) ↔
    ∃ k : ℕ, 0 < k ∧ ∃ X : Cover V k, ∃ val ov : Finset V → Fin k → Loc V O,
      IsWeakSection S X val ov := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨J, hJ, w, k, hk, X, val, ov, -, hw1, hXs, -⟩ := weak_mixture S he
    obtain ⟨j⟩ : Nonempty J := by
      by_contra hJe
      rw [not_nonempty_iff] at hJe
      simp at hw1
    exact ⟨k, Nat.pos_of_ne_zero (NeZero.ne k), X j, val j, ov j, hXs j⟩
  · rintro ⟨k, hk, X, val, ov, h⟩
    have : NeZero k := ⟨hk.ne'⟩
    exact ⟨_, descent_weak h⟩

/-! ### The presentation by overlaps -/

omit [Fintype V] [Fintype O] [DecidableEq O] in
/-- **Sections of the graph of overlaps are global sections**: admissible values `val c` of the contexts
that agree along the edges with values `ov F` of the overlaps are the restrictions of one global section. -/
theorem one_fold [Nonempty O] (S : Scenario V O) (val : Finset V → Loc V O) :
    ((∀ c ∈ S.ctx, S.adm c (val c) ∧ ∃ f, val c = ofGlobal c f) ∧
      ∃ ov : Finset V → Loc V O, ∀ c ∈ S.ctx, ∀ F, IsOverlap S F → F ⊆ c → restr F (val c) = ov F) ↔
    ∃ f, IsGlobal S f ∧ ∀ c ∈ S.ctx, val c = ofGlobal c f := by
  classical
  constructor
  · rintro ⟨h1, ov, h2⟩
    have hg : ∀ c, ∃ f : V → O, c ∈ S.ctx → val c = ofGlobal c f := fun c => by
      by_cases hc : c ∈ S.ctx
      · obtain ⟨f, hf⟩ := (h1 c hc).2; exact ⟨f, fun _ => hf⟩
      · exact ⟨fun _ => Classical.arbitrary O, fun h => absurd h hc⟩
    choose g hg using hg
    let f : V → O := fun v => if h : ∃ c ∈ S.ctx, v ∈ c then g h.choose v else Classical.arbitrary O
    have key : ∀ c ∈ S.ctx, val c = ofGlobal c f := by
      intro c hc
      rw [hg c hc]
      funext v
      by_cases hv : v ∈ c
      · have h : ∃ c ∈ S.ctx, v ∈ c := ⟨c, hc, hv⟩
        simp only [ofGlobal, hv, ite_true, f, dite_eq_left h]
        obtain ⟨hd, hvd⟩ := h.choose_spec
        by_cases e : c = h.choose
        · rw [← e]
        · have hF : IsOverlap S (c ∩ h.choose) :=
            ⟨c, hc, h.choose, hd, e, rfl, v, mem_inter.2 ⟨hv, hvd⟩⟩
          have h3 := (h2 c hc _ hF inter_subset_left).trans (h2 _ hd _ hF inter_subset_right).symm
          rw [hg c hc, hg _ hd] at h3
          have h4 := congrFun h3 v
          simpa [restr, ofGlobal, hv, hvd] using h4
      · simp [ofGlobal, hv]
    exact ⟨f, fun c hc => by rw [← key c hc]; exact (h1 c hc).1, key⟩
  · rintro ⟨f, hf, hval⟩
    refine ⟨fun c hc => ⟨by rw [hval c hc]; exact hf c hc, f, hval c hc⟩, fun F => ofGlobal F f,
      fun c hc F _ hFc => ?_⟩
    rw [hval c hc, restr_ofGlobal, inter_eq_left.2 hFc]

/-- **Compatible lotteries on the contexts are lotteries on the nodes of the graph of overlaps**: the
lotteries of the contexts agree on every intersection exactly when there are lotteries for the overlaps to
which they restrict along the edges. -/
theorem nodes (S : Scenario V O) (e : Finset V → Loc V O → ℝ)
    (h1 : ∀ c ∈ S.ctx, ∑ ρ, e c ρ = 1) :
    (∀ c ∈ S.ctx, ∀ c' ∈ S.ctx, ∀ τ, marg (e c) (c ∩ c') τ = marg (e c') (c ∩ c') τ) ↔
      ∃ q : Finset V → Loc V O → ℝ, ∀ c ∈ S.ctx, ∀ F, IsOverlap S F → F ⊆ c →
        ∀ τ, marg (e c) F τ = q F τ := by
  classical
  constructor
  · intro h
    refine ⟨fun F => if hF : ∃ c ∈ S.ctx, F ⊆ c then marg (e hF.choose) F else 0,
      fun c hc F _ hFc τ => ?_⟩
    have hF : ∃ c ∈ S.ctx, F ⊆ c := ⟨c, hc, hFc⟩
    dsimp only
    rw [dite_eq_left hF]
    obtain ⟨hd, hFd⟩ := hF.choose_spec
    rw [marg_of_sub (e c) (subset_inter hFc hFd) τ,
      marg_of_sub (e hF.choose) (subset_inter hFc hFd) τ]
    exact sum_congr rfl fun τ' _ => h c hc _ hd τ'
  · rintro ⟨q, hq⟩ c hc c' hc' τ
    by_cases hcc : c = c'
    · rw [hcc]
    by_cases hne : (c ∩ c').Nonempty
    · have hF : IsOverlap S (c ∩ c') := ⟨c, hc, c', hc', hcc, rfl, hne⟩
      rw [hq c hc _ hF inter_subset_left, hq c' hc' _ hF inter_subset_right]
    · rw [not_nonempty_iff_eq_empty] at hne
      have hr : ∀ ρ : Loc V O, restr (c ∩ c') ρ = fun _ => none := fun ρ => by
        funext v; simp [restr, hne]
      simp only [marg, hr]
      by_cases hτ : (fun _ => none : Loc V O) = τ
      · simp only [hτ, filter_true]
        rw [h1 c hc, h1 c' hc']
      · simp [hτ]

end WeakCovers
