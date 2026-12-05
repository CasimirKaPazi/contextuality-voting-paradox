/-
  *Consistency as an Extension Problem*, Section 3e: whole electorates as contexts, for three
  alternatives and anonymous rules, in the frame of `Scenarios.lean`.

  The variables are those of `ElectorateScenario.lean`, the non-empty profiles of at most n
  voters (`V n`), with the winner as value. The contexts are now the electorates N with all
  their non-empty sub-electorates, the profiles p with p ≤ N count by count (`sub N`). Admissible
  are the assignments that elect the Condorcet winner of every profile of the context that has
  one, and that elect at r the candidate elected at both p and q, for every join r = p + q of
  profiles of the context (p = q allowed: the reading of p + p with one variable).

  * `transfer`: the support of an empirical model passes between contexts: a section of positive
    weight in one context agrees on a set of shared variables with a section of positive weight
    in any other context that contains the set. This is all that is used of the probabilities.
  * `global_iff`: global sections are consistent Condorcet extensions on electorates of at most
    n voters, as for the joins (remark 2 of the section).
  * `no_a`: **the step of the proof**, for a profile Q0 and profiles A, B with Q0 + R = A + B,
    under conditions on Condorcet winners that are decided: no section of positive weight elects
    x at Q0. In the electorate Q0 + A the event "x at Q0" forces the third alternative y at A
    (a single voter s of Q0 rules out the other one), likewise at B in Q0 + B, and in the
    electorate Q0 + R the joins Q0 + R and A + B then elect x and y.
  * `level1`: **the Proposition**: from eight voters the scenario has no empirical model. The
    three cases of the Condorcet profile Q0 use Q1, Q5 and Q7 of `ConsistencyCertificates` and
    their cyclic renamings (`renamed`), with the voter bca of Q0 and its renamings as s. The
    conditions of `no_a` in each case are decided.

  The proof follows supports only and does not count probabilities, as the note says. Not here:
  the levels up to seven voters (the global sections are those of the join scenario, so the
  levels 4 and 3 would follow as in `ElectorateScenario.lean` once the renamings are shown to be
  a symmetry of this scenario), and the computation that every electorate of at most eleven
  voters has a local section.
-/

module

public import ElectorateScenario

@[expose] public section

open Finset Scenarios ConsistencyCertificates ElectorateScenario

namespace ElectorateContexts

/-! ### Supports pass between contexts -/

section Transfer

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
  {S : Scenario V O} {e : Finset V → Loc V O → ℝ}

lemma marg_ne_zero (hM : Model S e) {c : Finset V} (T : Finset V) {ρ : Loc V O}
    (h : e c ρ ≠ 0) : marg (e c) T (restr T ρ) ≠ 0 := by
  unfold marg
  have hpos : 0 < e c ρ := lt_of_le_of_ne (hM.nonneg c ρ) (Ne.symm h)
  exact (lt_of_lt_of_le hpos (single_le_sum (f := e c) (fun ρ' _ => hM.nonneg c ρ')
    (by simp))).ne'

lemma marg_eq (hM : Model S e) {c c' : Finset V} (hc : c ∈ S.ctx) (hc' : c' ∈ S.ctx)
    {T : Finset V} (hT : T ⊆ c ∩ c') (τ : Loc V O) : marg (e c) T τ = marg (e c') T τ := by
  rw [marg_of_sub _ hT, marg_of_sub _ hT]
  exact sum_congr rfl (fun τ' _ => hM.compat c hc c' hc' τ')

/-- **Supports pass between contexts.** -/
theorem transfer (hM : Model S e) {c c' : Finset V} (hc : c ∈ S.ctx) (hc' : c' ∈ S.ctx)
    {T : Finset V} (hT : T ⊆ c ∩ c') {f : V → O} (hf : e c (ofGlobal c f) ≠ 0) :
    ∃ f', e c' (ofGlobal c' f') ≠ 0 ∧ S.adm c' (ofGlobal c' f') ∧ ∀ v ∈ T, f' v = f v := by
  have h := marg_ne_zero hM T hf
  rw [marg_eq hM hc hc' hT] at h
  obtain ⟨ρ, hρ, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [mem_filter, mem_univ, true_and] at hρ
  obtain ⟨had, f', rfl⟩ := hM.supp c' hc' _ hne
  refine ⟨f', hne, had, fun v hv => ?_⟩
  have := congrFun hρ v
  have hc'v := (mem_inter.mp (hT hv)).2
  simp only [restr, ofGlobal, hv, hc'v, (mem_inter.mp (hT hv)).1, ↓reduceIte,
    Option.some.injEq] at this
  exact this

/-- Every context has a section of positive weight. -/
lemma exists_supp (hM : Model S e) {c : Finset V} (hc : c ∈ S.ctx) :
    ∃ f, e c (ofGlobal c f) ≠ 0 := by
  obtain ⟨ρ, -, hne⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hM.total c hc]; norm_num :
    ∑ ρ, e c ρ ≠ 0)
  obtain ⟨-, f, rfl⟩ := hM.supp c hc _ hne
  exact ⟨f, hne⟩

end Transfer

/-! ### The scenario -/

/-- p is a sub-electorate of N. -/
def Le (p N : Prof) : Prop := ∀ i, p i ≤ N i

instance (p N : Prof) : Decidable (Le p N) := by unfold Le; infer_instance

/-- The context of an electorate: its non-empty sub-electorates. -/
def sub {n : ℕ} (N : V n) : Finset (V n) := univ.filter fun p => Le p.1 N.1

lemma mem_sub {n : ℕ} {N p : V n} : p ∈ sub N ↔ Le p.1 N.1 := by simp [sub]

/-- The scenario with whole electorates as contexts. -/
def scenE (n : ℕ) : Scenario (V n) (Fin 3) where
  ctx := univ.image sub
  adm c ρ := (∀ r ∈ c, ∀ x y, CW r.1 x → ρ r = some y → y = x) ∧
    ∀ p ∈ c, ∀ q ∈ c, ∀ r ∈ c, r.1 = p.1 + q.1 → ∀ x, ρ p = some x → ρ q = some x →
      ρ r = some x

lemma sub_mem {n : ℕ} (N : V n) : sub N ∈ (scenE n).ctx := mem_image_of_mem _ (mem_univ _)

/-- An admissible section elects the Condorcet winner of a sub-electorate. -/
lemma adm_cw {n : ℕ} {N p : V n} {f : V n → Fin 3} (h : (scenE n).adm (sub N) (ofGlobal (sub N) f))
    (hp : Le p.1 N.1) {x : Fin 3} (hx : CW p.1 x) : f p = x :=
  h.1 p (mem_sub.mpr hp) x (f p) hx (ofG_mem f (mem_sub.mpr hp))

/-- An admissible section is consistent on the joins inside the electorate. -/
lemma adm_join {n : ℕ} {N p q r : V n} {f : V n → Fin 3}
    (h : (scenE n).adm (sub N) (ofGlobal (sub N) f)) (hp : Le p.1 N.1) (hq : Le q.1 N.1)
    (hr : Le r.1 N.1) (hj : r.1 = p.1 + q.1) (hpq : f p = f q) : f r = f p := by
  have := h.2 p (mem_sub.mpr hp) q (mem_sub.mpr hq) r (mem_sub.mpr hr) hj (f p)
    (ofG_mem f (mem_sub.mpr hp)) (by rw [ofG_mem f (mem_sub.mpr hq), hpq])
  rwa [ofG_mem f (mem_sub.mpr hr), Option.some.injEq] at this

lemma le_size_of {p N : Prof} (h : Le p N) : size p ≤ size N := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  simp only [size]; omega

lemma size_pos_of_cw {p : Prof} {x : Fin 3} (h : CW p x) : 0 < size p := by
  obtain ⟨y, hy⟩ : ∃ y : Fin 3, y ≠ x := ⟨x + 1, by fin_cases x <;> decide⟩
  have h1 := h y hy
  have : pref p x y ≤ size p := by
    simp only [pref, size]; split_ifs <;> omega
  omega

/-- **Global sections are consistent Condorcet extensions**, as for the joins. -/
theorem global_iff {n : ℕ} :
    (∃ f, IsGlobal (scenE n) f) ↔ ∃ W : Prof → Fin 3, CondDet n W ∧ ConsDet n W := by
  constructor
  · rintro ⟨f, hf⟩
    let W : Prof → Fin 3 := fun P => if h : 0 < size P ∧ size P ≤ n then f ⟨P, h⟩ else 0
    have hW : ∀ v : V n, W v.1 = f v := fun v => by simp only [W, v.2, and_self, ↓reduceDIte]; rfl
    refine ⟨W, fun p x hs hx => ?_, fun p q hp hq hs hpq => ?_⟩
    · let v : V n := ⟨p, size_pos_of_cw hx, hs⟩
      rw [show W p = W v.1 from rfl, hW]
      exact adm_cw (hf _ (sub_mem v)) (fun _ => le_rfl) hx
    · let vp : V n := ⟨p, hp, (size_le_left p q).trans hs⟩
      let vq : V n := ⟨q, hq, (size_le_right p q).trans hs⟩
      let vr : V n := ⟨p + q, hp.trans_le (size_le_left p q), hs⟩
      have hle : ∀ i, p i ≤ (p + q) i ∧ q i ≤ (p + q) i := fun i => by simp
      have := adm_join (hf _ (sub_mem vr)) (p := vp) (q := vq) (fun i => (hle i).1)
        (fun i => (hle i).2) (fun _ => le_rfl) rfl
        (by rw [← hW vp, ← hW vq]; exact hpq)
      change W vr.1 = W vp.1
      rw [hW, hW, this]
  · rintro ⟨W, hD, hC⟩
    refine ⟨fun v => W v.1, fun c hc => ?_⟩
    obtain ⟨N, -, rfl⟩ := mem_image.mp hc
    refine ⟨fun r hr x y hcw hy => ?_, fun p _ q _ r hr hj x hp hq => ?_⟩
    · rw [ofG_mem _ hr, Option.some.injEq] at hy
      rw [← hy]
      exact hD _ _ r.2.2 hcw
    · rw [ofG_mem _ ‹p ∈ sub N›, Option.some.injEq] at hp
      rw [ofG_mem _ ‹q ∈ sub N›, Option.some.injEq] at hq
      rw [ofG_mem _ hr, Option.some.injEq, hj]
      rw [hC p.1 q.1 p.2.1 q.2.1 (hj ▸ r.2.2) (hp.trans hq.symm), hp]

/-! ### The proposition -/

variable {n : ℕ} {e : Finset (V n) → Loc (V n) (Fin 3) → ℝ}

/-- A profile of at most eight voters as a variable. -/
def mk (h8 : 8 ≤ n) (P : Prof) (h : 0 < size P ∧ size P ≤ 8) : V n := ⟨P, h.1, h.2.trans h8⟩

lemma le_refl' (P : Prof) : Le P P := fun _ => le_rfl
lemma le_left (P Q : Prof) : Le P (P + Q) := fun i => by simp
lemma le_right (P Q : Prof) : Le Q (P + Q) := fun i => by simp
lemma le_trans' {P Q R : Prof} (h : Le P Q) (h' : Le Q R) : Le P R := fun i => (h i).trans (h' i)

/-- **The step**: in no section of positive weight is x elected at Q0. -/
theorem no_a (h8 : 8 ≤ n) (hM : Model (scenE n) e) (P0 A B R s : Prof) (x y z : Fin 3)
    (hP0 : 0 < size P0 ∧ size P0 ≤ 8) (hA : 0 < size A ∧ size A ≤ 8)
    (hB : 0 < size B ∧ size B ≤ 8) (hR : 0 < size R ∧ size R ≤ 8)
    (hs : 0 < size s ∧ size s ≤ 8) (hPA : 0 < size (P0 + A) ∧ size (P0 + A) ≤ 8)
    (hPB : 0 < size (P0 + B) ∧ size (P0 + B) ≤ 8) (hAs : 0 < size (A + s) ∧ size (A + s) ≤ 8)
    (hBs : 0 < size (B + s) ∧ size (B + s) ≤ 8) (hT : 0 < size (P0 + R) ∧ size (P0 + R) ≤ 8)
    (hAB : A + B = P0 + R) (hsP : Le s P0) (hxR : CW R x) (hyA : CW (P0 + A) y)
    (hyB : CW (P0 + B) y) (hzs : CW s z) (hyAs : CW (A + s) y) (hyBs : CW (B + s) y)
    (hxy : x ≠ y) (hzy : z ≠ y) (hxyz : ∀ w : Fin 3, w ≠ x → w ≠ z → w = y)
    {N : V n} (hN : Le P0 N.1) {f : V n → Fin 3} (hf : e (sub N) (ofGlobal (sub N) f) ≠ 0) :
    f (mk h8 P0 hP0) ≠ x := by
  intro hfx
  have l0 : Le P0 (P0 + R) := le_left P0 R
  -- into the electorate Q0 + R
  have hsub7 : ({mk h8 P0 hP0} : Finset (V n)) ⊆ sub N ∩ sub (mk h8 (P0 + R) hT) := by
    intro v hv
    rw [mem_singleton.mp hv]
    exact mem_inter.mpr ⟨mem_sub.mpr hN, mem_sub.mpr l0⟩
  obtain ⟨f7, hf7, had7, e7⟩ := transfer hM (sub_mem N) (sub_mem _) hsub7 hf
  have h70 : f7 (mk h8 P0 hP0) = x := by rw [e7 _ (mem_singleton_self _), hfx]
  -- in the electorate Q0 + A (and Q0 + B), x at Q0 forces y at A (and B)
  have side : ∀ (A : Prof) (hA : 0 < size A ∧ size A ≤ 8)
      (hPA : 0 < size (P0 + A) ∧ size (P0 + A) ≤ 8) (hAs : 0 < size (A + s) ∧ size (A + s) ≤ 8),
      Le A (P0 + R) → CW (P0 + A) y → CW (A + s) y → f7 (mk h8 A hA) = y := by
    intro A hA hPA hAs hAT hyA hyAs
    have hsub1 : ({mk h8 P0 hP0, mk h8 A hA} : Finset (V n)) ⊆
        sub (mk h8 (P0 + R) hT) ∩ sub (mk h8 (P0 + A) hPA) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_inter.mpr ⟨mem_sub.mpr l0, mem_sub.mpr (le_left P0 A)⟩
      · rw [mem_singleton.mp hv]
        exact mem_inter.mpr ⟨mem_sub.mpr hAT, mem_sub.mpr (le_right P0 A)⟩
    obtain ⟨f1, -, had1, e1⟩ := transfer hM (sub_mem _) (sub_mem _) hsub1 hf7
    have f10 : f1 (mk h8 P0 hP0) = x := by rw [e1 _ (by simp), h70]
    rw [← e1 (mk h8 A hA) (by simp)]
    have hc : f1 (mk h8 (P0 + A) hPA) = y := adm_cw had1 (le_refl' (P0 + A)) hyA
    have hsA : Le s (P0 + A) := le_trans' hsP (le_left P0 A)
    have hsv : f1 (mk h8 s hs) = z := adm_cw had1 hsA hzs
    apply hxyz
    · intro h
      have := adm_join had1 (p := mk h8 P0 hP0) (q := mk h8 A hA) (r := mk h8 (P0 + A) hPA)
        (le_left P0 A) (le_right P0 A) (le_refl' _) rfl (by rw [f10, h])
      rw [hc, f10] at this
      exact hxy this.symm
    · intro h
      have hAsl : Le (A + s) (P0 + A) := fun i => by
        have := hsP i; simp only [Pi.add_apply]; omega
      have := adm_join had1 (p := mk h8 A hA) (q := mk h8 s hs) (r := mk h8 (A + s) hAs)
        (le_right P0 A) hsA hAsl rfl (by rw [h, hsv])
      rw [adm_cw (p := mk h8 (A + s) hAs) had1 hAsl hyAs, h] at this
      exact hzy this.symm
  have fA := side A hA hPA hAs (by rw [← hAB]; exact le_left A B) hyA hyAs
  have fB := side B hB hPB hBs (by rw [← hAB]; exact le_right A B) hyB hyBs
  -- in the electorate Q0 + R both joins end at Q0 + R
  have j1 := adm_join had7 (p := mk h8 P0 hP0) (q := mk h8 R hR) (r := mk h8 (P0 + R) hT) l0
    (le_right P0 R) (le_refl' _) rfl
    (by rw [h70, adm_cw (p := mk h8 R hR) had7 (le_right P0 R) hxR])
  have j2 := adm_join had7 (p := mk h8 A hA) (q := mk h8 B hB) (r := mk h8 (P0 + R) hT)
    (hAB ▸ le_left A B : Le A (P0 + R)) (hAB ▸ le_right A B : Le B (P0 + R))
    (le_refl' _) hAB.symm (by rw [fA, fB])
  rw [j1, h70, fA] at j2
  exact hxy j2

/-- The profiles of the second and third case are the cyclic renamings (a to b, b to c, c to a)
of those of the first; Q0 is fixed. -/
lemma renamed : actP (finRotate 3) Q0 = Q0 ∧ actP (finRotate 3) Q1 = Q4 ∧
    actP (finRotate 3) Q5 = Q2 ∧ actP (finRotate 3) Q7 = Q8 ∧
    actP (finRotate 3) ![0, 0, 0, 1, 0, 0] = ![0, 0, 0, 0, 1, 0] ∧
    actP (finRotate 3) Q4 = ![0, 0, 2, 0, 1, 1] ∧ actP (finRotate 3) Q2 = Q3 ∧
    actP (finRotate 3) ![0, 0, 0, 0, 1, 0] = ![1, 0, 0, 0, 0, 0] ∧
    actP (finRotate 3) Q8 = Q0 + ![0, 0, 2, 0, 0, 3] := by decide

/-- **From eight voters, the scenario with whole electorates as contexts has no empirical
model.** -/
theorem level1 (h8 : 8 ≤ n) : Level1 (scenE n) := by
  rintro ⟨e, hM⟩
  set q0 := mk h8 Q0 (by decide)
  obtain ⟨f, hf⟩ := exists_supp hM (sub_mem q0)
  have hN : Le Q0 q0.1 := fun _ => le_rfl
  have hcases : f q0 = 0 ∨ f q0 = 1 ∨ f q0 = 2 := by
    generalize f q0 = w
    fin_cases w <;> simp
  rcases hcases with h | h | h
  · exact no_a h8 hM Q0 Q1 Q5 ![0, 3, 0, 0, 0, 2] ![0, 0, 0, 1, 0, 0] 0 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hN hf h
  · exact no_a h8 hM Q0 Q4 Q2 ![0, 2, 3, 0, 0, 0] ![0, 0, 0, 0, 1, 0] 1 0 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hN hf h
  · exact no_a h8 hM Q0 ![0, 0, 2, 0, 1, 1] Q3 ![0, 0, 2, 0, 0, 3] ![1, 0, 0, 0, 0, 0] 2 1 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hN hf h

end ElectorateContexts
