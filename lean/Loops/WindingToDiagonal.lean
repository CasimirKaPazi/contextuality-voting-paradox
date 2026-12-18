/-
  Section 9 of *Loops inside a System* (`notes/loops/loops-in-systems.md`): from the
  whole-number winding of a strategy-proof rule to the diagonal, for three
  alternatives and any finite set of voters, without Arrow's theorem.

  A rule G sends profiles of reported rankings (positions on the hexagon of
  `GlobalForm.lean`) to one of three outcomes, as in `GlobalFormSP.lean`. It is
  read as a game form: a voter's strategies are the rankings it may report.

  * `DominantAt G i k r`: for voter i with ranking k, the report r is a best
    reply to every profile of the others' reports;
  * `Dictatorial G`: some voter has, for every outcome, a report that produces
    it whatever the others report (Gibbard's definition);
  * `stay`: if the outcome is the top of ranking k and some voters change to
    reports that are dominant at k, the outcome stays;
  * `gibbard3`: if G takes all three outcomes and every voter has a dominant
    report at every ranking, G is dictatorial. This is Gibbard's theorem for
    these game forms, from the degree (`GlobalFormSP.gs`): the rule composed
    with the dominant reports is strategy-proof and unanimous, so one voter has
    winding 1 and the others 0;
  * `no_correct_strategist`: if G takes all three outcomes and is not
    dictatorial, some voter at some ranking has no strategist that is correct
    against opponents who can answer its report by any function
    (`LoopsInSystems.dominant_of_correct`).

  What is not here: more than three alternatives and rankings with ties, for
  which the dichotomy is `Dichotomy.lean`, from Gibbard's theorem by way of
  Arrow's (`Gibbard73.lean`); and strategy sets other than the rankings, which
  are in `GameForms.lean`.
-/

module

public import Symmetry.GlobalFormSP
public import Loops.LoopsInSystems

@[expose] public section

open Finset GlobalForm GlobalFormSP

namespace WindingToDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For voter i with ranking k, the report r is a best reply to the reports in c. -/
def BestReply (G : (ι → Fin 6) → Fin 3) (i : ι) (k : Fin 6) (c : ι → Fin 6) (r : Fin 6) : Prop :=
  ∀ r', ¬ pref k (G (setS {i} r' c)) (G (setS {i} r c))

/-- For voter i with ranking k, the report r is a best reply to everything. -/
def DominantAt (G : (ι → Fin 6) → Fin 3) (i : ι) (k : Fin 6) (r : Fin 6) : Prop :=
  ∀ c, BestReply G i k c r

/-- Gibbard's dictatorship: some voter can produce every outcome whatever the others report. -/
def Dictatorial (G : (ι → Fin 6) → Fin 3) : Prop :=
  ∃ i, ∀ x, ∃ r, ∀ c, G (setS {i} r c) = x

/-- Nothing is strictly preferred to the top. -/
lemma eq_top_of_not_pref : ∀ (k : Fin 6) (x : Fin 3), ¬ pref k (top k) x → x = top k := by
  decide

/-- Every outcome is the top of some ranking. -/
lemma exists_top : ∀ x : Fin 3, ∃ k : Fin 6, top k = x := by decide

omit [Fintype ι] in
/-- If the outcome is the top of k and the voters of S change to reports dominant at k, the
outcome stays. -/
theorem stay {G : (ι → Fin 6) → Fin 3} {σ : ι → Fin 6 → Fin 6} {k : Fin 6}
    (hσ : ∀ i, DominantAt G i k (σ i k)) (S : Finset ι) (c : ι → Fin 6) (hc : G c = top k) :
    G (fun j => if j ∈ S then σ j k else c j) = top k := by
  induction S using Finset.induction_on with
  | empty => simpa using hc
  | insert i S hi ih =>
    set old : ι → Fin 6 := fun j => if j ∈ S then σ j k else c j with hold
    have hnew : (fun j => if j ∈ insert i S then σ j k else c j) = setS {i} (σ i k) old := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [setS]
      · simp [setS, hj, hold]
    rw [hnew]
    have h := hσ i old (old i)
    rw [setS_self, ih] at h
    exact eq_top_of_not_pref k _ h

/-- **Gibbard's theorem for three outcomes with rankings as strategies, from the degree.** -/
theorem gibbard3 (G : (ι → Fin 6) → Fin 3) (honto : ∀ x, ∃ c, G c = x)
    (hdom : ∀ i k, ∃ r, DominantAt G i k r) : Dictatorial G := by
  choose σ hσ using hdom
  -- the rule composed with the dominant reports
  set G' : (ι → Fin 6) → Fin 3 := fun π => G (fun j => σ j (π j)) with hG'
  have hset : ∀ (π : ι → Fin 6) (i : ι) (r : Fin 6),
      (fun j => σ j (setS {i} r π j)) = setS {i} (σ i r) (fun j => σ j (π j)) := by
    intro π i r
    funext j
    by_cases hj : j = i
    · subst hj; simp [setS]
    · simp [setS, hj]
  have hSP : SP G' := by
    intro π i r
    have h := hσ i (π i) (fun j => σ j (π j)) (σ i r)
    have hself : setS {i} (σ i (π i)) (fun j => σ j (π j)) = fun j => σ j (π j) :=
      setS_self i (fun j => σ j (π j))
    rw [hself] at h
    show ¬ pref (π i) (G (fun j => σ j (setS {i} r π j))) (G (fun j => σ j (π j)))
    rw [hset]
    exact h
  have hU : UnanimousSP G' := by
    intro k
    obtain ⟨c, hc⟩ := honto (top k)
    have h := stay (fun i => hσ i k) univ c hc
    simpa [hG'] using h
  obtain ⟨i, hi⟩ := gs hSP hU
  refine ⟨i, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_top x
  refine ⟨σ i k, fun c => ?_⟩
  -- whatever the others report, move them to reports dominant for the outcome that occurs
  obtain ⟨k', hk'⟩ := exists_top (G (setS {i} (σ i k) c))
  have h := stay (fun j => hσ j k') (univ.erase i) (setS {i} (σ i k) c) hk'.symm
  have hprof : (fun j => if j ∈ univ.erase i then σ j k' else setS {i} (σ i k) c j)
      = fun j => σ j (setS {i} k (fun _ => k') j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [setS]
    · simp [setS, hj]
  rw [hprof] at h
  have h2 : G' (setS {i} k fun _ => k') = top k := by
    rw [hi, setS_apply_self]
  rw [← hk, ← h2, hk'.symm, ← h]

/-- **From the winding to the diagonal.** If a rule with three outcomes is not dictatorial, some
voter at some ranking has no strategist that is correct against opponents who can answer its
report by any function. -/
theorem no_correct_strategist (G : (ι → Fin 6) → Fin 3) (honto : ∀ x, ∃ c, G c = x)
    (hnd : ¬ Dictatorial G) :
    ∃ (i : ι) (k : Fin 6), ∀ (E : Type) (S : E → Fin 6) (opp : E → ι → Fin 6),
      (∀ f : Fin 6 → ι → Fin 6, ∃ e, opp e = f (S e)) →
        ¬ LoopsInSystems.Correct (fun c r => BestReply G i k c r) S opp := by
  by_contra hno
  push Not at hno
  apply hnd
  apply gibbard3 G honto
  intro i k
  obtain ⟨E, S, opp, hans, hcorr⟩ := hno i k
  exact LoopsInSystems.dominant_of_correct hcorr hans

end WindingToDiagonal
