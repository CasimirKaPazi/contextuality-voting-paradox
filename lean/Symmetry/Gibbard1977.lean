/-
  Gibbard's theorem of 1977 ("Manipulation of schemes that mix voting with
  chance", Econometrica 45, 665–681) for three alternatives and any finite set
  of voters: every SD-strategy-proof lottery rule is a mixture of SD-strategy-
  proof lottery rules, each unilateral or duple (`gibbard1977`). This is the
  hypothesis `ContextualFraction.Gibbard1977`, so Proposition 5 of *The Global
  Form* (`notes/symmetry/global-form.md`, Section 7) holds without it (`prop5_decomp`,
  `nc_iff`, `cf`, and in the scenario `nc_iff_deg_scenario`).

  Encoding as in `ContextualFraction.lean`: rankings are the six vertices of
  the hexagon abc, acb, cab, cba, bca, bac; step s goes from ranking s to s + 1,
  lowers `dn s`, raises `upA s` and leaves `SPDegree.fixd s` in place; the
  steps s and s + 3 swap the same pair. A scheme is a function from profiles to
  measures on the three alternatives.

  The proof is Gibbard's, specialised to three alternatives, where his chains
  of switches become loops around the hexagon.
  * `loc_of_model`, `model_of_loc` (Lemmas 1 and 2): a lottery rule is SD-SP
    exactly when it is localized (a step keeps the alternative it does not
    swap and the total of the pair, `Loc`) and nonperverse (`NP`).
  * `eff_isolated` (Lemma 3, pairwise isolation): the effect `eff` of a voter's
    step depends on the others only through their order of the pair it swaps.
  * `eff_decomp` (Lemma 3, decomposability): eff(s) − eff(s + 3) does not
    depend on the others. Gibbard's chain of switches is here one loop of the
    voter around the hexagon with the others ranking the third alternative
    first (`loop`).
  * `uni` (Lemma 4): voter k's unilateral component, a table of the least
    effects `mu` of k's steps over all ballots of the others (`utab`); it is
    localized, because the least effects satisfy the relations of the loops of
    the alternatives (`mu_rel`), and its effect at each step is the least one.
  * `rest_decomp`, `dup` (Lemma 5): the rule less its unilateral components is a
    constant (`d0`) plus one duple component per pair, the remainder read at
    the profile where every voter ranks the third alternative first and keeps
    the order of the pair (`prq`). The identity holds because both sides change
    alike at every step and agree at one profile (`eq_of_steps`).
  * `mixture_of_parts`: the components, each of constant weight, are scaled to
    lottery rules.

  Gibbard's theorem for more alternatives and his second corollary (ex ante
  Pareto optimality gives a dictator) are not here; his first corollary for
  any number of alternatives is `RandomDictatorship.random_dictatorship`.
-/

module

public import Symmetry.SPDegree
public import Symmetry.ContextualBridge

@[expose] public section

open Finset GlobalFormLottery
open ContextualFraction (Prof LRule slice Lot SDSPn Model lottery_slice)
open SPDegree (fixd swap_fix)

namespace Gibbard1977

/-! ### The steps of the hexagon -/

/-- The alternative a step lowers and the one it raises: at abc → acb, b and
    c; at acb → cab, a and c; and so on. -/
def dn : Fin 6 → Fin 3 := ![1, 0, 0, 2, 2, 1]
def upA : Fin 6 → Fin 3 := ![2, 2, 1, 1, 0, 0]

lemma dn_ne_up : ∀ s, dn s ≠ upA s := by decide
lemma fixd_ne_dn : ∀ s, fixd s ≠ dn s := by decide
lemma fixd_ne_up : ∀ s, fixd s ≠ upA s := by decide
lemma three : ∀ s (x : Fin 3), x = fixd s ∨ x = dn s ∨ x = upA s := by decide

/-! ### One voter: strategy-proofness step by step -/

lemma np_one {f : Rule} (hS : SDSP f) (s : Fin 6) : f s (upA s) ≤ f (s + 1) (upA s) := by
  have h1 := hS (s + 1) s
  have h2 := hS s (s + 1)
  fin_cases s <;> simp [top, sec, upA] at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma sdsp_of_steps {f : Rule} (hL : Lottery f) (hloc : ∀ s, f (s + 1) (fixd s) = f s (fixd s))
    (hnp : ∀ s, f s (upA s) ≤ f (s + 1) (upA s)) : SDSP f := by
  have l0 := (hL 0).2; have l1 := (hL 1).2; have l2 := (hL 2).2
  have l3 := (hL 3).2; have l4 := (hL 4).2; have l5 := (hL 5).2
  have a0 := hloc 0; have a1 := hloc 1; have a2 := hloc 2
  have a3 := hloc 3; have a4 := hloc 4; have a5 := hloc 5
  have b0 := hnp 0; have b1 := hnp 1; have b2 := hnp 2
  have b3 := hnp 3; have b4 := hnp 4; have b5 := hnp 5
  simp [fixd, upA] at a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
  intro r r'
  fin_cases r <;> fin_cases r' <;> simp [top, sec] <;> constructor <;> linarith

/-! ### Schemes: localized and nonperverse -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Localized (Gibbard, Lemma 1 (iii)): a step of one voter leaves the
    alternative it does not swap and the total of the swapped pair. -/
def Loc (d : LRule ι) : Prop := ∀ (π : Prof ι) k (s : Fin 6),
  d (Function.update π k (s + 1)) (fixd s) = d (Function.update π k s) (fixd s) ∧
  d (Function.update π k (s + 1)) (upA s) + d (Function.update π k (s + 1)) (dn s) =
    d (Function.update π k s) (upA s) + d (Function.update π k s) (dn s)

/-- Nonperverse: a step never lowers the alternative it raises. -/
def NP (d : LRule ι) : Prop :=
  ∀ (π : Prof ι) k (s : Fin 6), d (Function.update π k s) (upA s) ≤ d (Function.update π k (s + 1)) (upA s)

omit [Fintype ι] in
lemma loc_of_model {d : LRule ι} (hM : Model d) : Loc d ∧ NP d := by
  refine ⟨fun π k s => ?_, fun π k s => np_one (hM.2 π k) s⟩
  have hf := swap_fix (lottery_slice hM.1 π k) (hM.2 π k) s
  have s1 := (hM.1 (Function.update π k (s + 1))).2
  have s2 := (hM.1 (Function.update π k s)).2
  refine ⟨hf, ?_⟩
  unfold ContextualFraction.slice at hf
  have e : ∀ (p : Fin 3 → ℝ), p 0 + p 1 + p 2 = p (fixd s) + p (upA s) + p (dn s) := by
    intro p; fin_cases s <;> simp [fixd, upA, dn] <;> ring
  rw [e] at s1 s2
  linarith

omit [Fintype ι] in
/-- **Lemma 2 of Gibbard, one direction**: a localized, nonperverse lottery
    rule is SD-strategy-proof. -/
lemma model_of_loc {d : LRule ι} (hLot : Lot d) (hl : Loc d) (hn : NP d) : Model d :=
  ⟨hLot, fun π k => sdsp_of_steps (lottery_slice hLot π k) (fun s => (hl π k s).1) (hn π k)⟩

/-! ### Effects and pairwise isolation (Gibbard, Lemma 3) -/

/-- The effect of voter k's step s at π (the ballot of k in π is ignored). -/
def eff (d : LRule ι) (k : ι) (s : Fin 6) (π : Prof ι) : ℝ :=
  d (Function.update π k (s + 1)) (upA s) - d (Function.update π k s) (upA s)

omit [Fintype ι] in
lemma eff_dn {d : LRule ι} (hl : Loc d) (k : ι) (s : Fin 6) (π : Prof ι) :
    eff d k s π = d (Function.update π k s) (dn s) - d (Function.update π k (s + 1)) (dn s) := by
  have := (hl π k s).2; unfold eff; linarith

omit [Fintype ι] in
lemma eff_upd_self (d : LRule ι) (k : ι) (s : Fin 6) (π : Prof ι) (r : Fin 6) :
    eff d k s (Function.update π k r) = eff d k s π := by
  simp [eff, Function.update_idem]

omit [Fintype ι] in
/-- A step of another voter that swaps a different pair leaves the effect. -/
lemma eff_other_step {d : LRule ι} (hl : Loc d) {k j : ι} (hjk : j ≠ k) (π : Prof ι)
    (s t : Fin 6) (hst : fixd t ≠ fixd s) :
    eff d k s (Function.update π j (t + 1)) = eff d k s (Function.update π j t) := by
  have comm : ∀ (r q : Fin 6), Function.update (Function.update π j q) k r =
      Function.update (Function.update π k r) j q := fun r q =>
    Function.update_comm hjk _ _ _
  -- the moved alternative of j's step is one of the pair of k's step
  have hfx : fixd t = upA s ∨ fixd t = dn s := by
    rcases three s (fixd t) with h | h | h
    · exact absurd h hst
    · exact Or.inr h
    · exact Or.inl h
  rcases hfx with h | h
  · unfold eff
    rw [comm, comm, comm, comm, ← h, (hl (Function.update π k (s + 1)) j t).1,
      (hl (Function.update π k s) j t).1]
  · rw [eff_dn hl, eff_dn hl, comm, comm, comm, comm, ← h,
      (hl (Function.update π k (s + 1)) j t).1, (hl (Function.update π k s) j t).1]

/-- Voter's order of the pair of step s: the raised alternative above the
    lowered one. -/
def pos (r : Fin 6) (x : Fin 3) : ℕ := if x = top r then 0 else if x = sec r then 1 else 2

def bit (r s : Fin 6) : Bool := decide (pos r (upA s) < pos r (dn s))

/-- Two rankings with the same order of a pair are joined by at most two
    steps that do not swap it. -/
lemma arc : ∀ s r r' : Fin 6, bit r s = bit r' s → r' = r ∨ (r' = r + 1 ∧ fixd r ≠ fixd s) ∨
    (r = r' + 1 ∧ fixd r' ≠ fixd s) ∨ (r' = r + 2 ∧ fixd r ≠ fixd s ∧ fixd (r + 1) ≠ fixd s) ∨
    (r = r' + 2 ∧ fixd r' ≠ fixd s ∧ fixd (r' + 1) ≠ fixd s) := by decide

omit [Fintype ι] in
lemma eff_one {d : LRule ι} (hl : Loc d) {k j : ι} (hjk : j ≠ k) (π : Prof ι) (s r r' : Fin 6)
    (hb : bit r s = bit r' s) :
    eff d k s (Function.update π j r') = eff d k s (Function.update π j r) := by
  have st : ∀ q, fixd q ≠ fixd s →
      eff d k s (Function.update π j (q + 1)) = eff d k s (Function.update π j q) :=
    fun q hq => by
      have := eff_other_step hl hjk (Function.update π j q) s q hq
      simpa [Function.update_idem] using this
  rcases arc s r r' hb with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · rfl
  · exact st r h
  · exact (st r' h).symm
  · rw [show r + 2 = r + 1 + 1 by rw [add_assoc]; rfl, st _ h2, st r h1]
  · rw [show r' + 2 = r' + 1 + 1 by rw [add_assoc]; rfl, st _ h2, st r' h1]

omit [Fintype ι] in
/-- **Pairwise isolation**: the effect of voter k's step depends on the others
    only through their order of the pair the step swaps. -/
theorem eff_isolated [Finite ι] {d : LRule ι} (hl : Loc d) (k : ι) (s : Fin 6) (π π' : Prof ι)
    (hb : ∀ j, j ≠ k → bit (π j) s = bit (π' j) s) : eff d k s π = eff d k s π' := by
  have : Fintype ι := Fintype.ofFinite ι
  have h : ∀ S : Finset ι, eff d k s (fun j => if j ∈ S ∧ j ≠ k then π' j else π j) =
      eff d k s π := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      by_cases hak : a = k
      · subst hak
        have e : (fun j => if j ∈ insert a S ∧ j ≠ a then π' j else π j) =
            fun j => if j ∈ S ∧ j ≠ a then π' j else π j := by
          funext j; by_cases hj : j = a <;> simp [hj]
        rw [e, ih]
      · have e : (fun j => if j ∈ insert a S ∧ j ≠ k then π' j else π j) = Function.update
            (fun j => if j ∈ S ∧ j ≠ k then π' j else π j) a (π' a) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [hak]
          · simp [hj]
        have e2 : (fun j => if j ∈ S ∧ j ≠ k then π' j else π j) = Function.update
            (fun j => if j ∈ S ∧ j ≠ k then π' j else π j) a (π a) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [ha]
          · simp [hj]
        rw [e, eff_one hl hak _ s (π a) (π' a) (hb a hak), ← e2, ih]
  have := h univ
  have e : (fun j => if j ∈ (univ : Finset ι) ∧ j ≠ k then π' j else π j) =
      Function.update π' k (π k) := by
    funext j; by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [e, eff_upd_self] at this
  exact this.symm

/-! ### Decomposability (Gibbard, Lemma 3) -/

/-- A ranking with the alternative that step s leaves in place on top, and the
    same order of the pair as r. -/
def zTop (r s : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun q => decide (top q = fixd s) && bit q s == bit r s).getD 0

lemma zTop_spec : ∀ r s : Fin 6, top (zTop r s) = fixd s ∧ bit (zTop r s) s = bit r s := by
  decide

lemma bit_s3 : ∀ r r' s : Fin 6, bit r s = bit r' s → bit r (s + 3) = bit r' (s + 3) := by decide

lemma fixd_s3 : ∀ s : Fin 6, fixd (s + 3) = fixd s := by decide
lemma dn_s3 : ∀ s : Fin 6, dn (s + 3) = upA s := by decide
lemma s3_ne : ∀ s : Fin 6, s + 3 ≠ s := by decide
lemma up_s3_ne : ∀ s : Fin 6, upA (s + 3) ≠ upA s := by decide
lemma pair_cases : ∀ s t : Fin 6, fixd t = fixd s → t = s ∨ t = s + 3 := by decide
lemma ztop_bit : ∀ s t r r' : Fin 6, top r = fixd s → top r' = fixd s → fixd t = dn s →
    bit r t = bit r' t := by decide

omit [Fintype ι] in
/-- The loop around the hexagon, with the others ranking the third alternative
    on top. -/
lemma loop {d : LRule ι} [Finite ι] (hl : Loc d) (k : ι) (s : Fin 6) (π π' : Prof ι)
    (hπ : ∀ j, j ≠ k → top (π j) = fixd s) (hπ' : ∀ j, j ≠ k → top (π' j) = fixd s) :
    eff d k s π - eff d k (s + 3) π = eff d k s π' - eff d k (s + 3) π' := by
  set y := upA s
  let A : Fin 6 → ℝ := fun r => d (Function.update π k r) y - d (Function.update π' k r) y
  let cf : Fin 6 → ℝ := fun t => if upA t = y then 1 else if dn t = y then -1 else 0
  have hstep : ∀ t, A (t + 1) - A t = cf t * (eff d k t π - eff d k t π') := by
    intro t
    simp only [A, cf]
    by_cases hu : upA t = y
    · simp only [hu, ↓reduceIte, one_mul]; unfold eff; rw [hu]; ring
    by_cases hd : dn t = y
    · simp only [hu, hd, ↓reduceIte]; rw [eff_dn hl, eff_dn hl, hd]; ring
    · simp only [hu, hd, ↓reduceIte, zero_mul]
      have hf : fixd t = y := by
        rcases three t y with h | h | h
        · exact h.symm
        · exact absurd h.symm hd
        · exact absurd h.symm hu
      rw [← hf, (hl π k t).1, (hl π' k t).1]; ring
  have htel : ∑ t : Fin 6, (A (t + 1) - A t) = 0 := by
    rw [Fin.sum_univ_six]
    simp only [show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
      show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl,
      show (4 : Fin 6) + 1 = 5 from rfl, show (5 : Fin 6) + 1 = 0 from rfl]
    ring
  simp only [hstep] at htel
  rw [Fintype.sum_eq_add s (s + 3) (s3_ne s).symm] at htel
  · have h1 : cf s = 1 := by simp [cf, y]
    have h2 : cf (s + 3) = -1 := by simp [cf, y, dn_s3, up_s3_ne]
    rw [h1, h2] at htel
    linarith
  · rintro t ⟨ht1, ht2⟩
    by_cases hft : fixd t = fixd s
    · rcases pair_cases s t hft with h | h
      · exact absurd h ht1
      · exact absurd h ht2
    rcases three s (fixd t) with h | h | h
    · exact absurd h hft
    · rw [eff_isolated hl k t π π' fun j hj =>
        ztop_bit s t (π j) (π' j) (hπ j hj) (hπ' j hj) h]
      ring
    · have : cf t = 0 := by
        have hu : upA t ≠ y := fun e => fixd_ne_up t (h.trans e.symm)
        have hd : dn t ≠ y := fun e => fixd_ne_dn t (h.trans e.symm)
        simp [cf, hu, hd]
      rw [this, zero_mul]

omit [Fintype ι] in
/-- **Decomposability**: eff(s) − eff(s + 3), the two steps that swap one pair,
    does not depend on the other voters. -/
theorem eff_decomp {d : LRule ι} [Finite ι] (hl : Loc d) (k : ι) (s : Fin 6) (π π' : Prof ι) :
    eff d k s π - eff d k (s + 3) π = eff d k s π' - eff d k (s + 3) π' := by
  let hat : Prof ι → Prof ι := fun π j => if j = k then π k else zTop (π j) s
  have hb : ∀ π : Prof ι, ∀ j, j ≠ k → bit (π j) s = bit (hat π j) s := fun π j hj => by
    simp [hat, hj, (zTop_spec _ _).2]
  have e : ∀ π : Prof ι, eff d k s π - eff d k (s + 3) π =
      eff d k s (hat π) - eff d k (s + 3) (hat π) := fun π => by
    rw [eff_isolated hl k s π (hat π) (hb π),
      eff_isolated hl k (s + 3) π (hat π) fun j hj => bit_s3 _ _ s (hb π j hj)]
  rw [e π, e π']
  exact loop hl k s _ _ (fun j hj => by simp [hat, hj, (zTop_spec _ _).1])
    (fun j hj => by simp [hat, hj, (zTop_spec _ _).1])

/-! ### Functions that no step changes -/

omit [Fintype ι] in
/-- A function of profiles that no step of any voter changes is constant. -/
lemma step_const [Finite ι] {β : Type*} (H : Prof ι → β)
    (h : ∀ π k (s : Fin 6), H (Function.update π k (s + 1)) = H (Function.update π k s))
    (π π' : Prof ι) : H π = H π' := by
  have : Fintype ι := Fintype.ofFinite ι
  have one : ∀ π k (r : Fin 6), H (Function.update π k r) = H (Function.update π k 0) := by
    intro π k r
    have : ∀ n : ℕ, ∀ r : Fin 6, r.val = n → H (Function.update π k r) = H (Function.update π k 0) := by
      intro n
      induction n with
      | zero => intro r hr; rw [show r = 0 from Fin.ext hr]
      | succ n ih =>
        intro r hr
        have hr' : r = (⟨n, by omega⟩ : Fin 6) + 1 := by
          ext; simp [Fin.val_add]; omega
        rw [hr', h, ih _ rfl]
    exact this _ r rfl
  have upd : ∀ π k (r : Fin 6), H (Function.update π k r) = H π := fun π k r => by
    rw [one, ← one π k (π k), Function.update_eq_self]
  have hS : ∀ S : Finset ι, H (fun j => if j ∈ S then π' j else π j) = H π := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (fun j => if j ∈ insert a S then π' j else π j) =
          Function.update (fun j => if j ∈ S then π' j else π j) a (π' a) := by
        funext j; by_cases hj : j = a
        · subst hj; simp
        · simp [hj]
      rw [e, upd, ih]
  have := hS univ
  simp only [mem_univ, ↓reduceIte] at this
  exact this.symm

omit [Fintype ι] in
/-- Two functions with the same change at every step that agree at one profile
    agree everywhere. -/
lemma eq_of_steps [Finite ι] (F G : Prof ι → ℝ)
    (h : ∀ π k (s : Fin 6), F (Function.update π k (s + 1)) - F (Function.update π k s) =
      G (Function.update π k (s + 1)) - G (Function.update π k s))
    (π₀ : Prof ι) (h0 : F π₀ = G π₀) (π : Prof ι) : F π = G π := by
  have := step_const (fun π => F π - G π) (fun π k s => by have := h π k s; linarith)
    π π₀
  linarith

/-! ### The least effects -/

/-- The least effect of voter k's step s over all ballots of the others. -/
noncomputable def mu (d : LRule ι) (k : ι) (s : Fin 6) : ℝ :=
  (univ : Finset (Prof ι)).inf' univ_nonempty (eff d k s)

lemma mu_le (d : LRule ι) (k : ι) (s : Fin 6) (π : Prof ι) : mu d k s ≤ eff d k s π :=
  inf'_le _ (mem_univ π)

lemma mu_attained (d : LRule ι) (k : ι) (s : Fin 6) : ∃ π, mu d k s = eff d k s π := by
  obtain ⟨π, -, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := Prof ι)) (eff d k s)
  exact ⟨π, h⟩

lemma mu_nonneg {d : LRule ι} (hn : NP d) (k : ι) (s : Fin 6) : 0 ≤ mu d k s := by
  obtain ⟨π, h⟩ := mu_attained d k s
  rw [h]; unfold eff; linarith [hn π k s]

/-- The least effects of the two steps of a pair differ as the effects do. -/
lemma mu_s3 {d : LRule ι} (hl : Loc d) (k : ι) (s : Fin 6) (π : Prof ι) :
    mu d k s - mu d k (s + 3) = eff d k s π - eff d k (s + 3) π := by
  obtain ⟨π1, h1⟩ := mu_attained d k s
  obtain ⟨π2, h2⟩ := mu_attained d k (s + 3)
  have d1 := eff_decomp hl k s π π1
  have d2 := eff_decomp hl k s π π2
  have l1 := mu_le d k (s + 3) π1
  have l2 := mu_le d k s π2
  linarith

omit [Fintype ι] in
/-- The loop of an alternative around the hexagon, at fixed other ballots. -/
lemma loop_alt {d : LRule ι} (hl : Loc d) (k : ι) (π : Prof ι) :
    -eff d k 1 π - eff d k 2 π + eff d k 4 π + eff d k 5 π = 0 ∧
    eff d k 0 π + eff d k 1 π - eff d k 3 π - eff d k 4 π = 0 := by
  have e : ∀ s : Fin 6, d (Function.update π k (s + 1)) (upA s) -
      d (Function.update π k s) (upA s) = eff d k s π := fun s => rfl
  have f : ∀ s : Fin 6, d (Function.update π k s) (dn s) -
      d (Function.update π k (s + 1)) (dn s) = eff d k s π := fun s => (eff_dn hl k s π).symm
  have g : ∀ s : Fin 6, d (Function.update π k (s + 1)) (fixd s) =
      d (Function.update π k s) (fixd s) := fun s => (hl π k s).1
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  have f0 := f 0; have f1 := f 1; have f2 := f 2; have f3 := f 3; have f4 := f 4; have f5 := f 5
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5
  simp only [upA, dn, fixd, show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
    show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl,
    show (4 : Fin 6) + 1 = 5 from rfl, show (5 : Fin 6) + 1 = 0 from rfl] at *
  simp at *
  constructor <;> linarith

/-- The relations of the least effects that make the unilateral component
    local. -/
lemma mu_rel {d : LRule ι} (hl : Loc d) (k : ι) :
    mu d k 4 + mu d k 5 = mu d k 1 + mu d k 2 ∧ mu d k 0 + mu d k 1 = mu d k 3 + mu d k 4 := by
  let π : Prof ι := fun _ => 0
  have r0 := mu_s3 hl k 0 π
  have r1 := mu_s3 hl k 1 π
  have r2 := mu_s3 hl k 2 π
  obtain ⟨l1, l2⟩ := loop_alt hl k π
  simp only [show (0 : Fin 6) + 3 = 3 from rfl, show (1 : Fin 6) + 3 = 4 from rfl,
    show (2 : Fin 6) + 3 = 5 from rfl] at r0 r1 r2
  constructor <;> linarith

/-! ### The unilateral components (Gibbard, Lemma 4) -/

/-- The unilateral component as a table: the probability of x at ranking r is
    the sum of the least effects of the steps that raise x from the bottom to
    its place in r. -/
def utab (m : Fin 6 → ℝ) (r : Fin 6) (x : Fin 3) : ℝ :=
  ![![m 4 + m 5, m 0, 0], ![m 2 + m 1, 0, m 0], ![m 2, 0, m 0 + m 1],
    ![0, m 2, m 4 + m 3], ![0, m 2 + m 3, m 4], ![m 4, m 0 + m 5, 0]] r x

lemma utab_step (m : Fin 6 → ℝ) (h1 : m 4 + m 5 = m 1 + m 2) (h2 : m 0 + m 1 = m 3 + m 4)
    (s : Fin 6) : utab m (s + 1) (fixd s) = utab m s (fixd s) ∧
      utab m (s + 1) (upA s) - utab m s (upA s) = m s ∧
      utab m s (dn s) - utab m (s + 1) (dn s) = m s := by
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> simp [utab, fixd, upA, dn] <;> linarith

lemma utab_nonneg (m : Fin 6 → ℝ) (hm : ∀ s, 0 ≤ m s) (r : Fin 6) (x : Fin 3) :
    0 ≤ utab m r x := by
  have := hm 0; have := hm 1; have := hm 2; have := hm 3; have := hm 4; have := hm 5
  fin_cases r <;> fin_cases x <;> simp [utab] <;> linarith

/-- Voter k's unilateral component of d. -/
noncomputable def uni (d : LRule ι) (k : ι) : LRule ι := fun π x => utab (mu d k) (π k) x

lemma uni_eff {d : LRule ι} (hl : Loc d) (k j : ι) (s : Fin 6) (π : Prof ι) :
    Loc (uni d k) ∧ eff (uni d k) j s π = if j = k then mu d k s else 0 := by
  obtain ⟨h1, h2⟩ := mu_rel hl k
  have hst := utab_step (mu d k) h1 h2
  refine ⟨fun π j s => ?_, ?_⟩
  · unfold uni
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self]
      obtain ⟨a, b, c⟩ := hst s
      exact ⟨a, by linarith⟩
    · simp [Function.update_of_ne (Ne.symm hjk)]
  · unfold eff uni
    by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self, ↓reduceIte]; exact (hst s).2.1
    · simp [Function.update_of_ne (Ne.symm hjk), hjk]

lemma uni_np {d : LRule ι} (hl : Loc d) (hn : NP d) (k : ι) : NP (uni d k) := fun π j s => by
  have := (uni_eff hl k j s π).2
  have h0 := mu_nonneg hn k s
  unfold eff at this
  split_ifs at this <;> linarith

/-! ### The remainder -/

/-- The rule less its unilateral components. -/
noncomputable def rest (d : LRule ι) : LRule ι := fun π x => d π x - ∑ k, uni d k π x

lemma rest_loc {d : LRule ι} (hl : Loc d) : Loc (rest d) := by
  intro π j s
  have hu : ∀ k, Loc (uni d k) := fun k => (uni_eff hl k j s π).1
  unfold rest
  refine ⟨?_, ?_⟩
  · rw [(hl π j s).1, sum_congr rfl fun k _ => (hu k π j s).1]
  · have e := sum_congr rfl fun k (_ : k ∈ univ) => (hu k π j s).2
    rw [sum_add_distrib, sum_add_distrib] at e
    linarith [(hl π j s).2]

lemma rest_eff {d : LRule ι} (hl : Loc d) (k : ι) (s : Fin 6) (π : Prof ι) :
    eff (rest d) k s π = eff d k s π - mu d k s := by
  have : ∑ i, eff (uni d i) k s π = mu d k s := by
    rw [sum_congr rfl fun i _ => (uni_eff hl i k s π).2]
    simp
  unfold eff rest at *
  rw [← this, sum_sub_distrib]
  ring

lemma rest_eff_nonneg {d : LRule ι} (hl : Loc d) (k : ι) (s : Fin 6) (π : Prof ι) :
    0 ≤ eff (rest d) k s π := by
  rw [rest_eff hl]; linarith [mu_le d k s π]

/-- The effects of the remainder are the same for both steps of a pair. -/
lemma rest_eff_s3 {d : LRule ι} (hl : Loc d) (k : ι) (s : Fin 6) (π : Prof ι) :
    eff (rest d) k (s + 3) π = eff (rest d) k s π := by
  rw [rest_eff hl, rest_eff hl]; linarith [mu_s3 hl k s π]

/-! ### The duple components (Gibbard, Lemma 5) -/

omit [Fintype ι] in
/-- The change of an alternative's probability at a step of a localized scheme. -/
lemma chg {d : LRule ι} (hl : Loc d) (Q : Prof ι) (k : ι) (t : Fin 6) (x : Fin 3) :
    d (Function.update Q k (t + 1)) x - d (Function.update Q k t) x =
      if x = upA t then eff d k t Q else if x = dn t then -eff d k t Q else 0 := by
  by_cases hu : x = upA t
  · subst hu; simp [eff]
  by_cases hd : x = dn t
  · subst hd; simp only [hu, ↓reduceIte]; rw [eff_dn hl]; ring
  · simp only [hu, hd, ↓reduceIte]
    rcases three t x with h | h | h
    · rw [h, (hl Q k t).1]; ring
    · exact absurd h hd
    · exact absurd h hu

omit [Fintype ι] in
/-- A function that does not change when one voter moves within an admissible
    set of rankings takes one value on all admissible profiles. -/
lemma const_on [Finite ι] {β : Type*} (H : Prof ι → β) (Adm : Fin 6 → Prop)
    (h : ∀ π j r, (∀ i, Adm (π i)) → Adm r → H (Function.update π j r) = H π)
    (π π' : Prof ι) (hπ : ∀ j, Adm (π j)) (hπ' : ∀ j, Adm (π' j)) : H π = H π' := by
  have : Fintype ι := Fintype.ofFinite ι
  have hS : ∀ S : Finset ι, H (fun j => if j ∈ S then π' j else π j) = H π := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (fun j => if j ∈ insert a S then π' j else π j) =
          Function.update (fun j => if j ∈ S then π' j else π j) a (π' a) := by
        funext j; by_cases hj : j = a
        · subst hj; simp
        · simp [hj]
      rw [e, h _ _ _ (fun i => by by_cases hi : i ∈ S <;> simp [hi, hπ, hπ']) (hπ' a), ih]
  have := hS univ
  simp only [mem_univ, ↓reduceIte] at this
  exact this.symm

lemma bot_adj : ∀ (x : Fin 3) (r r' : Fin 6), pos r x = 2 → pos r' x = 2 →
    r' = r ∨ (r' = r + 1 ∧ fixd r = x) ∨ (r = r' + 1 ∧ fixd r' = x) := by decide

omit [Fintype ι] in
/-- The probability of x under a localized scheme is the same at all profiles
    where every voter ranks x last. -/
lemma bot_const [Finite ι] {d : LRule ι} (hl : Loc d) (x : Fin 3) (π π' : Prof ι)
    (hπ : ∀ j, pos (π j) x = 2) (hπ' : ∀ j, pos (π' j) x = 2) : d π x = d π' x := by
  refine const_on (fun π => d π x) (fun r => pos r x = 2) (fun π j r hπ hr => ?_) π π' hπ hπ'
  have e : ∀ q, d (Function.update π j (q + 1)) (fixd q) = d (Function.update π j q) (fixd q) :=
    fun q => (hl π j q).1
  rcases bot_adj x (π j) r (hπ j) hr with h | ⟨h, hf⟩ | ⟨h, hf⟩
  · rw [h, Function.update_eq_self]
  · rw [h, ← hf, e, Function.update_eq_self]
  · conv_rhs => rw [← Function.update_eq_self j π, h]
    rw [← hf, e]

/-- The step whose pair leaves out q. -/
def stepOf (q : Fin 3) : Fin 6 := ⟨q.val, by omega⟩

lemma fixd_stepOf : ∀ q : Fin 3, fixd (stepOf q) = q := by decide

/-- The profile with every voter's ranking moved to have q on top, keeping the
    order of the other two. -/
def prq (π : Prof ι) (q : Fin 3) : Prof ι := fun j => zTop (π j) (stepOf q)

/-- A ranking with x last. -/
def botR : Fin 3 → Fin 6 := ![3, 1, 0]

lemma botR_pos : ∀ x : Fin 3, pos (botR x) x = 2 := by decide

/-- The constant component. -/
noncomputable def d0 (d : LRule ι) (x : Fin 3) : ℝ := rest d (fun _ => botR x) x

/-- The duple component of the pair that leaves out q. -/
noncomputable def dup (d : LRule ι) (q : Fin 3) : LRule ι := fun π w =>
  if w = q then 0 else rest d (prq π q) w - d0 d w

lemma zTop_eq : ∀ r r' e : Fin 6, bit r e = bit r' e → zTop r e = zTop r' e := by decide
lemma bit_off : ∀ s e : Fin 6, fixd s ≠ fixd e → bit (s + 1) e = bit s e := by decide
lemma zTop_step : ∀ s e : Fin 6, fixd s = fixd e →
    (zTop (s + 1) e = zTop s e + 1 ∧ upA (zTop s e) = upA s ∧ dn (zTop s e) = dn s) ∨
    (zTop s e = zTop (s + 1) e + 1 ∧ upA (zTop (s + 1) e) = dn s ∧ dn (zTop (s + 1) e) = upA s) := by
  decide
lemma bit_zTop : ∀ r s e : Fin 6, fixd s = fixd e → bit (zTop r e) s = bit r s := by decide
lemma pos_zTop : ∀ (r : Fin 6) (q x : Fin 3), pos r x = 2 → q ≠ x →
    pos (zTop r (stepOf q)) x = 2 := by decide
lemma pair_of : ∀ s t : Fin 6, upA t = upA s → dn t = dn s → t = s ∨ t = s + 3 := by decide
lemma pair_of' : ∀ s t : Fin 6, upA t = dn s → dn t = upA s → t = s ∨ t = s + 3 := by decide

omit [Fintype ι] in
lemma prq_upd (π : Prof ι) (q : Fin 3) (k : ι) (r : Fin 6) :
    prq (Function.update π k r) q = Function.update (prq π q) k (zTop r (stepOf q)) := by
  funext j; by_cases hj : j = k
  · subst hj; simp [prq]
  · simp [prq, hj]

/-- The effect of the remainder at a step depends on the others only through
    their order of its pair, and is the same at the moved profile. -/
lemma rest_eff_prq {d : LRule ι} (hl : Loc d) (k : ι) (s t : Fin 6) (π : Prof ι)
    (ht : t = s ∨ t = s + 3) : eff (rest d) k t (prq π (fixd s)) = eff (rest d) k s π := by
  have hiso : eff (rest d) k s (prq π (fixd s)) = eff (rest d) k s π :=
    eff_isolated (rest_loc hl) k s _ _ fun j _ =>
      bit_zTop (π j) s (stepOf (fixd s)) (fixd_stepOf _).symm
  rcases ht with rfl | rfl
  · exact hiso
  · rw [rest_eff_s3 hl, hiso]

/-- The change of a duple component at a step. -/
lemma dup_chg {d : LRule ι} (hl : Loc d) (q : Fin 3) (π : Prof ι) (k : ι) (s : Fin 6)
    (w : Fin 3) : dup d q (Function.update π k (s + 1)) w - dup d q (Function.update π k s) w =
      if fixd s = q ∧ w ≠ q then
        (if w = upA s then eff (rest d) k s π else if w = dn s then -eff (rest d) k s π else 0)
      else 0 := by
  unfold dup
  by_cases hw : w = q
  · simp [hw]
  simp only [hw, ↓reduceIte, prq_upd]
  by_cases hq : fixd s = q
  · rw [ite_eq_left ⟨hq, hw⟩]
    subst hq
    have hc := chg (rest_loc hl) (prq π (fixd s)) k
    rcases zTop_step s (stepOf (fixd s)) (fixd_stepOf _).symm with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e1]
      have := hc (zTop s (stepOf (fixd s))) w
      rw [e2, e3, rest_eff_prq hl k s _ π (pair_of s _ e2 e3)] at this
      linarith
    · rw [e1]
      have := hc (zTop (s + 1) (stepOf (fixd s))) w
      rw [e2, e3, rest_eff_prq hl k s _ π (pair_of' s _ e2 e3)] at this
      have hne : upA s ≠ dn s := (dn_ne_up s).symm
      by_cases hu : w = upA s
      · subst hu; simp only [hne, ↓reduceIte] at this ⊢; linarith
      · by_cases hd : w = dn s
        · subst hd; simp only [hu, ↓reduceIte] at this ⊢; linarith
        · simp only [hu, hd, ↓reduceIte] at this ⊢; linarith
  · rw [ite_eq_right (fun h => hq h.1)]
    rw [zTop_eq (s + 1) s _ (bit_off s _ (by rwa [fixd_stepOf]))]
    ring

/-- **The decomposition of the remainder** (Gibbard, Lemma 5): the constant
    component plus the duple components. -/
theorem rest_decomp {d : LRule ι} (hl : Loc d) (π : Prof ι) (x : Fin 3) :
    rest d π x = d0 d x + ∑ q, dup d q π x := by
  refine eq_of_steps (fun π => rest d π x) (fun π => d0 d x + ∑ q, dup d q π x)
    (fun π k s => ?_) (fun _ => botR x) ?_ π
  · rw [chg (rest_loc hl), add_sub_add_left_eq_sub, ← sum_sub_distrib]
    simp only [dup_chg hl]
    by_cases hx : x = fixd s
    · subst hx; simp [fixd_ne_up s, fixd_ne_dn s]
    · rw [Finset.sum_eq_single (fixd s)]
      · simp only [true_and]; rw [ite_eq_left hx]
      · intro q _ hq; simp [Ne.symm hq]
      · simp
  · have h0 : ∀ q, dup d q (fun _ => botR x) x = 0 := by
      intro q
      unfold dup
      split_ifs with hq
      · rfl
      · rw [bot_const (rest_loc hl) x (prq (fun _ => botR x) q) (fun _ => botR x)
          (fun j => pos_zTop _ q x (botR_pos x) (Ne.symm hq)) (fun _ => botR_pos x)]
        unfold d0; ring
    simp [h0, d0]

/-! ### Properties of the components -/

lemma dup_loc_np {d : LRule ι} (hl : Loc d) (q : Fin 3) : Loc (dup d q) ∧ NP (dup d q) := by
  refine ⟨fun π k s => ⟨?_, ?_⟩, fun π k s => ?_⟩
  · have := dup_chg hl q π k s (fixd s)
    simp only [ne_eq, and_not_self, ↓reduceIte] at this
    linarith
  · have h1 := dup_chg hl q π k s (upA s)
    have h2 := dup_chg hl q π k s (dn s)
    by_cases hq : fixd s = q
    · subst hq
      have c1 : upA s ≠ fixd s := (fixd_ne_up s).symm
      have c2 : dn s ≠ fixd s := (fixd_ne_dn s).symm
      simp only [↓reduceIte, (dn_ne_up s), true_and] at h1 h2
      rw [ite_eq_left c1] at h1
      rw [ite_eq_left c2] at h2
      linarith
    · simp [hq] at h1 h2; linarith
  · have h1 := dup_chg hl q π k s (upA s)
    have h0 := rest_eff_nonneg hl k s π
    simp only [↓reduceIte] at h1
    split_ifs at h1 <;> linarith

/-- The ranking with q on top and w last. -/
def tb (q w : Fin 3) : Fin 6 :=
  ((List.finRange 6).find? fun r => decide (top r = q) && decide (pos r w = 2)).getD 0

lemma tb_spec : ∀ q w : Fin 3, q ≠ w → top (tb q w) = q ∧ pos (tb q w) w = 2 := by decide

lemma tb_adj : ∀ (q w : Fin 3) (r : Fin 6), q ≠ w → top r = q → pos r w ≠ 2 →
    (r = tb q w + 1 ∧ upA (tb q w) = w) ∨ (tb q w = r + 1 ∧ dn r = w) := by decide

lemma pos_top : ∀ (r : Fin 6) (w : Fin 3), top r ≠ w → pos r w ≠ 0 := by decide

/-- The remainder at a profile where all voters rank q first is at least the
    constant component. -/
lemma rest_ge {d : LRule ι} (hl : Loc d) {q w : Fin 3} (hqw : q ≠ w) :
    ∀ n (Q : Prof ι), (∀ j, top (Q j) = q) →
      (univ.filter fun j => pos (Q j) w ≠ 2).card = n → d0 d w ≤ rest d Q w := by
  intro n
  induction n with
  | zero =>
    intro Q _ hn
    rw [card_eq_zero, filter_eq_empty_iff] at hn
    unfold d0
    rw [bot_const (rest_loc hl) w (fun _ => botR w) Q (fun _ => botR_pos w)
      (fun j => by simpa using hn (mem_univ j))]
  | succ n ih =>
    intro Q hQ hn
    obtain ⟨j, hj⟩ : (univ.filter fun j => pos (Q j) w ≠ 2).Nonempty := by
      rw [← card_pos, hn]; omega
    rw [mem_filter] at hj
    set Q' := Function.update Q j (tb q w)
    have hQ' : ∀ i, top (Q' i) = q := fun i => by
      by_cases hi : i = j
      · subst hi; simp [Q', (tb_spec q w hqw).1]
      · simp [Q', hi, hQ i]
    have hn' : (univ.filter fun i => pos (Q' i) w ≠ 2).card = n := by
      have e : (univ.filter fun i => pos (Q' i) w ≠ 2) =
          (univ.filter fun i => pos (Q i) w ≠ 2).erase j := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [Q', (tb_spec q w hqw).2]
        · simp [Q', hi]
      rw [e, card_erase_of_mem (mem_filter.mpr hj), hn]; rfl
    have h1 := ih Q' hQ' hn'
    have hc := chg (rest_loc hl) Q' j
    rcases tb_adj q w (Q j) hqw (hQ j) hj.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hc (tb q w) w
      rw [← e1, show Function.update Q' j (Q j) = Q by simp [Q'], e2,
        show Function.update Q' j (tb q w) = Q' by simp [Q']] at this
      simp only [↓reduceIte] at this
      linarith [rest_eff_nonneg hl j (tb q w) Q']
    · have := hc (Q j) w
      have e3 : Function.update Q' j (Q j) = Q := by simp [Q']
      have e4 : Function.update Q' j (Q j + 1) = Q' := by rw [← e1]; simp [Q']
      rw [e3, e4, e2] at this
      have hne : ¬ w = upA (Q j) := fun h => dn_ne_up (Q j) (e2.trans h)
      simp only [hne, ↓reduceIte] at this
      rw [eff_upd_self] at this
      linarith [rest_eff_nonneg hl j (Q j) Q]

lemma dup_nonneg {d : LRule ι} (hl : Loc d) (q : Fin 3) (π : Prof ι) (w : Fin 3) :
    0 ≤ dup d q π w := by
  unfold dup
  split_ifs with hw
  · exact le_rfl
  · have := rest_ge hl (Ne.symm hw) _ (prq π q)
      (fun j => (zTop_spec _ _).1.trans (fixd_stepOf q)) rfl
    linarith

lemma dup_weight {d : LRule ι} (hl : Loc d) (q : Fin 3) (π π' : Prof ι) :
    ∑ w, dup d q π w = ∑ w, dup d q π' w := by
  refine step_const (fun π => ∑ w, dup d q π w) (fun π k s => ?_) π π'
  have e : ∑ w, dup d q (Function.update π k (s + 1)) w - ∑ w, dup d q (Function.update π k s) w
      = 0 := by
    rw [← sum_sub_distrib]
    simp only [dup_chg hl]
    by_cases hq : fixd s = q
    · subst hq
      fin_cases s <;> simp [Fin.sum_univ_three, fixd, upA, dn]
    · simp [hq]
  linarith

lemma utab_bot : ∀ (m : Fin 6 → ℝ) (x : Fin 3), utab m (botR x) x = 0 := by
  intro m x; fin_cases x <;> simp [utab, botR]

lemma d0_nonneg {d : LRule ι} (h0 : ∀ π x, 0 ≤ d π x) (x : Fin 3) : 0 ≤ d0 d x := by
  unfold d0 rest uni
  simp [utab_bot, h0]

lemma uni_weight {d : LRule ι} (hl : Loc d) (k : ι) (π π' : Prof ι) :
    ∑ w, uni d k π w = ∑ w, uni d k π' w := by
  refine step_const (fun π => ∑ w, uni d k π w) (fun π j s => ?_) π π'
  have e : ∀ w, uni d k (Function.update π j (s + 1)) w - uni d k (Function.update π j s) w =
      if w = upA s then eff (uni d k) j s π else if w = dn s then -eff (uni d k) j s π else 0 :=
    chg (uni_eff hl k j s π).1 π j s
  have : ∑ w, (uni d k (Function.update π j (s + 1)) w - uni d k (Function.update π j s) w) = 0 := by
    simp only [e]
    fin_cases s <;> simp [Fin.sum_univ_three, upA, dn]
  rw [sum_sub_distrib] at this
  linarith

/-! ### The theorem -/

omit [Fintype ι] in
/-- Parts that are nonnegative, of constant weight, localized, nonperverse and
    unilateral or duple, and add up to a lottery rule, give it as a mixture of
    SD-SP lottery rules, each unilateral or duple. -/
lemma mixture_of_parts {J : Type*} [Fintype J] {L : LRule ι} (hLot : Lot L) (comp : J → LRule ι)
    (hc0 : ∀ j π y, 0 ≤ comp j π y) (hW : ∀ j π π', ∑ y, comp j π y = ∑ y, comp j π' y)
    (hloc : ∀ j, Loc (comp j)) (hnp : ∀ j, NP (comp j))
    (hud : ∀ j, ContextualFraction.Unilateral (comp j) ∨ ContextualFraction.Duple (comp j))
    (hsum : ∀ π y, L π y = ∑ j, comp j π y) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (K : Fin n → LRule ι),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, Model (K j)) ∧
        (∀ j, ContextualFraction.Unilateral (K j) ∨ ContextualFraction.Duple (K j)) ∧
          ∀ π x, L π x = ∑ j, w j * K j π x := by
  let π₀ : Prof ι := fun _ => 0
  let W : J → ℝ := fun j => ∑ y, comp j π₀ y
  have hW0 : ∀ j, 0 ≤ W j := fun j => sum_nonneg fun y _ => hc0 j π₀ y
  have hWπ : ∀ j π, ∑ y, comp j π y = W j := fun j π => hW j π π₀
  let K : J → LRule ι := fun j => if W j = 0 then fun _ y => pt 0 y else fun π y => comp j π y / W j
  have hzero : ∀ j π y, W j = 0 → comp j π y = 0 := fun j π y h =>
    (sum_eq_zero_iff_of_nonneg fun y _ => hc0 j π y).mp ((hWπ j π).trans h) y (mem_univ y)
  have hpart : ∀ j π y, W j * K j π y = comp j π y := fun j π y => by
    by_cases h : W j = 0
    · rw [h, zero_mul, hzero j π y h]
    · simp only [K, h, ↓reduceIte]; field_simp
  have hpt : ∀ x, ∑ y, pt x y = 1 := fun x => by simp [pt]
  have hmodel : ∀ j, Model (K j) := fun j => by
    by_cases h : W j = 0
    · simp only [K, h, ↓reduceIte]
      refine model_of_loc (fun π => ⟨fun x => by unfold pt; split_ifs <;> norm_num, ?_⟩)
        (fun π k s => ⟨rfl, rfl⟩) (fun π k s => le_rfl)
      have := hpt 0; rw [Fin.sum_univ_three] at this; exact this
    · have hpos : 0 < W j := lt_of_le_of_ne (hW0 j) (Ne.symm h)
      simp only [K, h, ↓reduceIte]
      refine model_of_loc (fun π => ⟨fun x => div_nonneg (hc0 j π x) hpos.le, ?_⟩)
        (fun π k s => ⟨?_, ?_⟩) (fun π k s => div_le_div_of_nonneg_right (hnp j π k s) hpos.le)
      · have := hWπ j π; rw [Fin.sum_univ_three] at this
        field_simp; linarith
      · rw [(hloc j π k s).1]
      · have := (hloc j π k s).2; field_simp; linarith
  have hud' : ∀ j, ContextualFraction.Unilateral (K j) ∨ ContextualFraction.Duple (K j) :=
    fun j => by
      by_cases h : W j = 0
      · right; refine ⟨0, 0, fun π x hx _ => ?_⟩
        simp only [K, h, ↓reduceIte, pt, hx]
      · simp only [K, h, ↓reduceIte]
        rcases hud j with ⟨k, hk⟩ | ⟨a, b, hab⟩
        · left
          exact ⟨k, fun π π' e => funext fun y => by
            show comp j π y / W j = comp j π' y / W j; rw [hk π π' e]⟩
        · right
          exact ⟨a, b, fun π x h1 h2 => by
            show comp j π x / W j = 0; rw [hab π x h1 h2, zero_div]⟩
  have hsW : ∑ j, W j = 1 := by
    have h1 := (hLot π₀).2
    rw [← Fin.sum_univ_three (f := L π₀)] at h1
    simp only [hsum π₀] at h1
    rw [sum_comm] at h1
    exact h1
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun i => W (e.symm i), fun i => K (e.symm i), fun i => hW0 _, ?_,
    fun i => hmodel _, fun i => hud' _, fun π x => ?_⟩
  · rw [Equiv.sum_comp e.symm W]; exact hsW
  · rw [Equiv.sum_comp e.symm (fun j => W j * K j π x), hsum]
    exact sum_congr rfl fun j _ => (hpart j π x).symm

lemma pair_out : ∀ q x : Fin 3, x ≠ q + 1 → x ≠ q + 2 → x = q := by decide

/-- **Gibbard's theorem (1977) for three alternatives**: every SD-strategy-proof
    lottery rule is a mixture of SD-strategy-proof lottery rules, each
    unilateral or duple. -/
theorem gibbard1977 : ContextualFraction.Gibbard1977 ι := by
  intro L hM
  obtain ⟨hl, hn⟩ := loc_of_model hM
  have h0 : ∀ π x, 0 ≤ L π x := fun π x => (hM.1 π).1 x
  let comp : (Fin 3 ⊕ ι ⊕ Fin 3) → LRule ι := fun j => match j with
    | .inl x => fun _ y => d0 L x * pt x y
    | .inr (.inl k) => uni L k
    | .inr (.inr q) => dup L q
  refine mixture_of_parts hM.1 comp ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (x | k | q) π y
    · exact mul_nonneg (d0_nonneg h0 x) (by unfold pt; split_ifs <;> norm_num)
    · exact utab_nonneg _ (mu_nonneg hn k) _ _
    · exact dup_nonneg hl q π y
  · rintro (x | k | q) π π'
    · rfl
    · exact uni_weight hl k π π'
    · exact dup_weight hl q π π'
  · rintro (x | k | q)
    · exact fun π k s => ⟨rfl, rfl⟩
    · exact (uni_eff hl k k 0 (fun _ => 0)).1
    · exact (dup_loc_np hl q).1
  · rintro (x | k | q)
    · exact fun π k s => le_rfl
    · exact uni_np hl hn k
    · exact (dup_loc_np hl q).2
  · rintro (x | k | q)
    · right; exact ⟨x, x, fun π y hy _ => by show d0 L x * pt x y = 0; simp [pt, hy]⟩
    · left; exact ⟨k, fun π π' e => funext fun y => by simp [comp, uni, e]⟩
    · right
      refine ⟨q + 1, q + 2, fun π y h1 h2 => ?_⟩
      simp [comp, dup, pair_out q y h1 h2]
  · intro π y
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hr := rest_decomp hl π y
    unfold rest at hr
    have hc : ∑ x : Fin 3, d0 L x * pt x y = d0 L y := by
      simp [pt, mul_ite]
    simp only [comp, hc]
    linarith

/-! ### Proposition 5 of *The Global Form* without hypothesis -/

open ContextualFraction (NC NCc T2 degAt) in
/-- **Proposition 5, the decomposition**, without hypothesis. -/
theorem prop5_decomp [Nonempty ι] {L : LRule ι} (hL : Model L) :
    ∃ (N : LRule ι) (c D : ι → ℝ), NCc N (1 - ∑ i, c i) ∧ (∀ i, 0 ≤ c i) ∧
      (∀ π i, degAt L π i = D i) ∧ (∀ i, c i = 2 * max 0 (-D i)) ∧
      ∀ π x, L π x = N π x + ∑ i, c i * T2 i π x :=
  ContextualFraction.prop5_decomp gibbard1977 hL

open ContextualFraction (NC degAt) in
/-- A lottery rule is non-contextual exactly when no degree is negative,
    without hypothesis. -/
theorem nc_iff [Nonempty ι] {L : LRule ι} (hL : Model L) : NC L ↔ ∀ π i, 0 ≤ degAt L π i :=
  ContextualFraction.nc_iff gibbard1977 hL

open ContextualFraction (NC degAt) in
/-- **Proposition 5, the contextual fraction**, without hypothesis:
    CF = 2 · Σ_i max(0, −deg_i). -/
theorem cf [Nonempty ι] {L : LRule ι} (hL : Model L) (π : Prof ι) :
    IsLeast {lam : ℝ | 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ N M : LRule ι, NC N ∧ Model M ∧
      ∀ π x, L π x = (1 - lam) * N π x + lam * M π x}
      (2 * ∑ i, max 0 (-degAt L π i)) :=
  ContextualFraction.cf gibbard1977 hL π

/-- **Proposition 5 in the scenario**, without hypothesis: an SD-SP lottery
    rule admits a non-contextual empirical model of the Gibbard–Satterthwaite
    scenario exactly when no degree is negative. -/
theorem nc_iff_deg_scenario [Nonempty ι] (L : GSScenario.Prof ι (Fin 3) → Fin 3 → ℝ)
    (h0 : ∀ π a, 0 ≤ L π a) (h1 : ∀ π, ∑ a, L π a = 1) (hS : GSScenario.SDSPRule L) :
    (∃ e, Scenarios.Model GSScenario.GS e ∧ GSScenario.HasMarginals e L ∧
        Scenarios.NonContextual GSScenario.GS e) ↔
      ∀ π i, 0 ≤ ContextualFraction.degAt (ContextualBridge.hexL L) π i :=
  ContextualBridge.nc_iff_deg_scenario gibbard1977 L h0 h1 hS

end Gibbard1977
