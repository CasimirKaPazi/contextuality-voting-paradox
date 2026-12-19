/-
  Sections 9 and 9a of *Loops inside a System* (`notes/loops/loops-in-systems.md`) for any
  finite set of at least three outcomes: the results of `WindingToDiagonal.lean` and
  `GameForms.lean`, there for three outcomes on the hexagon, with preferences the strict
  rankings `GibbardMany.Rank α` (injective maps to ℕ, smaller is better). Each reduces to the
  Gibbard–Satterthwaite theorem for any finite number of alternatives, `GibbardMany.gs`, which
  itself comes from the degree on triples.

  Rules with rankings as reports.
  * `BestReply G i k c r`, `DominantAt G i k r`: for voter i with ranking k, the report r is a
    best reply to the reports c, or to every profile of reports;
  * `Dictatorial G`: some voter has, for every outcome, a report that produces it whatever the
    others report (Gibbard's definition, as in `WindingToDiagonal.Dictatorial`);
  * `stay`: if the outcome is the top of k and some voters change to reports dominant at k, the
    outcome stays;
  * `gibbard`: if G is onto and every voter has a dominant report at every ranking, G is
    dictatorial; `gibbard_composed`: the rule composed with the dominant reports is the
    dictatorship of one voter;
  * `no_correct_strategist`: if G is onto and not dictatorial, some voter at some ranking has no
    strategist correct against opponents who can answer its report by any function.

  Game forms with any strategy sets.
  * `Dominant`, `Forces`, `Nash`, `Reaches`: as in `GameForms.lean`, with `Rank α`;
  * `gibbard_forms`: dominant strategies everywhere and onto give a player who forces every
    outcome;
  * `nash_mono`: an equilibrium stays one when nothing rises above its outcome;
  * `sp_of_nash`: if every profile of rankings has an equilibrium and all equilibria of a profile
    have one outcome, that outcome, as a rule on rankings, is strategy-proof. On the hexagon this
    went around one player's loop of six adjacent swaps (`GameForms.swap_of_nash`,
    `GameForms.loopSP`); here it is one step through the ranking that puts the misreported
    outcome first and the true one second (`GibbardMany.lift`), the usual passage from Maskin
    monotonicity to strategy-proofness;
  * `nash`: under the same assumptions, with g onto, the outcome of every equilibrium is the top
    of one player's ranking;
  * `reaches`: that player can reach every outcome against every profile of the others.

  Differences from the three-outcome files: the outcomes are any finite type with at least three
  elements (`3 ≤ Fintype.card α`), and the top of a ranking is a predicate (`GibbardMany.IsTop`)
  rather than a function, so "the outcome is the top of π i" reads `∀ x, IsTop (π i) x → g s = x`.
  Reports and strategies are changed by `Function.update` instead of `GlobalForm.setS`.

  What is not here: rankings with ties.
-/

module

public import Symmetry.GibbardMany
public import Loops.LoopsInSystems

@[expose] public section

open Finset GibbardMany

namespace WindingToDiagonalMany

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-! ### Rankings -/

/-- The ranking r with x moved to the top. -/
def raise (x : α) (r : Rank α) : Rank α :=
  ⟨fun z => if z = x then 0 else r.1 z + 1, fun a b h => by
    simp only at h
    split_ifs at h <;> first | (subst_vars; rfl) | omega | exact r.2 (by omega)⟩

lemma raise_top (x : α) (r : Rank α) : IsTop (raise x r) x := by
  intro z hz
  simp [raise, hz]

/-- Every outcome is the top of some ranking. -/
lemma exists_top [Fintype α] (x : α) : ∃ k : Rank α, IsTop k x := ⟨raise x base, raise_top x _⟩

/-- Nothing is strictly preferred to the top. -/
lemma eq_of_top {k : Rank α} {x z : α} (hx : IsTop k x) (h : ¬ k.1 x < k.1 z) : z = x := by
  by_contra hz
  exact h (hx z hz)

/-- Nothing is ranked above the top. -/
lemma not_lt_top {k : Rank α} {x : α} (hx : IsTop k x) (z : α) : ¬ k.1 z < k.1 x := by
  intro h
  by_cases hz : z = x
  · subst hz; exact lt_irrefl _ h
  · exact lt_asymm h (hx z hz)

lemma lift_top (y x : α) (r : Rank α) : IsTop (lift y x r) y := by
  intro z hz
  simp only [lift, hz, ↓reduceIte]
  split_ifs <;> omega

/-- In `lift y x r` only y lies above x. -/
lemma lift_lt_snd {y x z : α} {r : Rank α} (hxy : y ≠ x) (h : (lift y x r).1 z < (lift y x r).1 x) :
    z = y := by
  by_contra hzy
  simp only [lift, hzy, Ne.symm hxy, ↓reduceIte] at h
  split_ifs at h <;> omega

/-! ### Rules with rankings as reports -/

/-- For voter i with ranking k, the report r is a best reply to the reports in c. -/
def BestReply (G : (ι → Rank α) → α) (i : ι) (k : Rank α) (c : ι → Rank α) (r : Rank α) :
    Prop :=
  ∀ r', ¬ k.1 (G (Function.update c i r')) < k.1 (G (Function.update c i r))

/-- For voter i with ranking k, the report r is a best reply to everything. -/
def DominantAt (G : (ι → Rank α) → α) (i : ι) (k : Rank α) (r : Rank α) : Prop :=
  ∀ c, BestReply G i k c r

/-- Gibbard's dictatorship: some voter can produce every outcome whatever the others report. -/
def Dictatorial (G : (ι → Rank α) → α) : Prop :=
  ∃ i, ∀ x, ∃ r, ∀ c, G (Function.update c i r) = x

/-- If the outcome is a top of k and the voters of T change to reports dominant at k, the
outcome stays. -/
theorem stay {G : (ι → Rank α) → α} {σ : ι → Rank α → Rank α} {k : Rank α} {x : α}
    (hx : IsTop k x) (hσ : ∀ i, DominantAt G i k (σ i k)) (T : Finset ι) (c : ι → Rank α)
    (hc : G c = x) : G (fun j => if j ∈ T then σ j k else c j) = x := by
  induction T using Finset.induction_on with
  | empty => simpa using hc
  | insert i T hi ih =>
    set old : ι → Rank α := fun j => if j ∈ T then σ j k else c j with hold
    have hnew : (fun j => if j ∈ insert i T then σ j k else c j)
        = Function.update old i (σ i k) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hold]
    rw [hnew]
    have h := hσ i old (old i)
    rw [Function.update_eq_self, ih] at h
    exact eq_of_top hx h

omit [DecidableEq α] in
/-- The rule composed with chosen dominant reports is strategy-proof. -/
theorem composed_sp {G : (ι → Rank α) → α} {σ : ι → Rank α → Rank α}
    (hσ : ∀ i k, DominantAt G i k (σ i k)) : SP (fun π => G (fun j => σ j (π j))) := by
  intro π i r
  have h := hσ i (π i) (fun j => σ j (π j)) (σ i r)
  rw [Function.update_eq_self] at h
  have hset : (fun j => σ j (Function.update π i r j))
      = Function.update (fun j => σ j (π j)) i (σ i r) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [hset]
  exact h

/-- With G onto, the rule composed with dominant reports is onto. -/
theorem composed_onto [Fintype ι] [Fintype α] {G : (ι → Rank α) → α} {σ : ι → Rank α → Rank α}
    (honto : Onto G) (hσ : ∀ i k, DominantAt G i k (σ i k)) :
    Onto (fun π => G (fun j => σ j (π j))) := by
  intro x
  obtain ⟨k, hk⟩ := exists_top x
  obtain ⟨c, hc⟩ := honto x
  refine ⟨fun _ => k, ?_⟩
  simpa using stay hk (fun i => hσ i k) univ c hc

/-- **Gibbard's theorem with rankings as strategies, composed form.** With dominant reports σ
for every voter at every ranking and G onto, the rule `π ↦ G (σ · (π ·))` is the dictatorship
of one voter. -/
theorem gibbard_composed [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α)
    (G : (ι → Rank α) → α) (honto : Onto G) (σ : ι → Rank α → Rank α)
    (hσ : ∀ i k, DominantAt G i k (σ i k)) :
    ∃ i, ∀ (π : ι → Rank α) x, IsTop (π i) x → G (fun j => σ j (π j)) = x :=
  gs h3 (composed_sp hσ) (composed_onto honto hσ)

/-- **Gibbard's theorem for any finite set of at least three outcomes with rankings as
strategies, from the degree.** -/
theorem gibbard [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (G : (ι → Rank α) → α)
    (honto : Onto G) (hdom : ∀ i k, ∃ r, DominantAt G i k r) : Dictatorial G := by
  choose σ hσ using hdom
  obtain ⟨i, hi⟩ := gibbard_composed h3 G honto σ hσ
  refine ⟨i, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_top x
  refine ⟨σ i k, fun c => ?_⟩
  -- whatever the others report, move them to reports dominant for the outcome that occurs
  obtain ⟨k', hk'⟩ := exists_top (G (Function.update c i (σ i k)))
  have h := stay hk' (fun j => hσ j k') (univ.erase i) (Function.update c i (σ i k)) rfl
  have hprof : (fun j => if j ∈ univ.erase i then σ j k' else Function.update c i (σ i k) j)
      = fun j => σ j (Function.update (fun _ => k') i k j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hprof] at h
  rw [← h]
  exact hi _ x (by simpa using hk)

/-- **From the winding to the diagonal, any finite set of at least three outcomes.** If an onto
rule is not dictatorial, some voter at some ranking has no strategist that is correct against
opponents who can answer its report by any function. -/
theorem no_correct_strategist [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α)
    (G : (ι → Rank α) → α) (honto : Onto G) (hnd : ¬ Dictatorial G) :
    ∃ (i : ι) (k : Rank α), ∀ (E : Type) (S : E → Rank α) (opp : E → ι → Rank α),
      (∀ f : Rank α → ι → Rank α, ∃ e, opp e = f (S e)) →
        ¬ LoopsInSystems.Correct (fun c r => BestReply G i k c r) S opp := by
  by_contra hno
  push Not at hno
  apply hnd
  apply gibbard h3 G honto
  intro i k
  obtain ⟨E, S, opp, hans, hcorr⟩ := hno i k
  exact LoopsInSystems.dominant_of_correct hcorr hans

/-! ### Game forms with any strategy sets -/

variable {S : ι → Type*}

/-- For player i with ranking k, the strategy t is a best reply to everything. -/
def Dominant (g : (∀ i, S i) → α) (i : ι) (k : Rank α) (t : S i) : Prop :=
  ∀ (s : ∀ i, S i) (t' : S i), ¬ k.1 (g (Function.update s i t')) < k.1 (g (Function.update s i t))

/-- Player i has, for every outcome, a strategy that produces it whatever the others do. -/
def Forces (g : (∀ i, S i) → α) (i : ι) : Prop :=
  ∀ x, ∃ t : S i, ∀ s : ∀ i, S i, g (Function.update s i t) = x

/-- Player i can reach every outcome against every profile of the others. -/
def Reaches (g : (∀ i, S i) → α) (i : ι) : Prop :=
  ∀ (s : ∀ i, S i) (x : α), ∃ t : S i, g (Function.update s i t) = x

/-- At the rankings π no player gains by changing its own strategy. -/
def Nash (g : (∀ i, S i) → α) (π : ι → Rank α) (s : ∀ i, S i) : Prop :=
  ∀ (i : ι) (t : S i), ¬ (π i).1 (g (Function.update s i t)) < (π i).1 (g s)

/-- If the outcome is a top of k and the players of T change to strategies dominant at k, the
outcome stays. -/
theorem stay_forms {g : (∀ i, S i) → α} {σ : ∀ i, Rank α → S i} {k : Rank α} {x : α}
    (hx : IsTop k x) (hσ : ∀ i, Dominant g i k (σ i k)) (T : Finset ι) (s : ∀ i, S i)
    (hs : g s = x) : g (fun j => if j ∈ T then σ j k else s j) = x := by
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | insert i T hi ih =>
    set old : ∀ i, S i := fun j => if j ∈ T then σ j k else s j with hold
    have hnew : (fun j => if j ∈ insert i T then σ j k else s j)
        = Function.update old i (σ i k) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hold]
    rw [hnew]
    have h := hσ i old (old i)
    rw [Function.update_eq_self, ih] at h
    exact eq_of_top hx h

/-- **Gibbard's theorem for any finite set of at least three outcomes and any strategy sets,
from the degree.** -/
theorem gibbard_forms [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (g : (∀ i, S i) → α)
    (honto : ∀ x, ∃ s, g s = x) (hdom : ∀ i k, ∃ t, Dominant g i k t) : ∃ i, Forces g i := by
  choose σ hσ using hdom
  set G' : (ι → Rank α) → α := fun π => g (fun j => σ j (π j)) with hG'
  have hset : ∀ (π : ι → Rank α) (i : ι) (r : Rank α),
      (fun j => σ j (Function.update π i r j)) = Function.update (fun j => σ j (π j)) i (σ i r) := by
    intro π i r
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hSP : SP G' := by
    intro π i r
    have h := hσ i (π i) (fun j => σ j (π j)) (σ i r)
    rw [Function.update_eq_self] at h
    simp only [hG', hset]
    exact h
  have hO : Onto G' := by
    intro x
    obtain ⟨k, hk⟩ := exists_top x
    obtain ⟨s, hs⟩ := honto x
    refine ⟨fun _ => k, ?_⟩
    simpa [hG'] using stay_forms hk (fun i => hσ i k) univ s hs
  obtain ⟨i, hi⟩ := gs h3 hSP hO
  refine ⟨i, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_top x
  refine ⟨σ i k, fun s => ?_⟩
  obtain ⟨k', hk'⟩ := exists_top (g (Function.update s i (σ i k)))
  have h := stay_forms hk' (fun j => hσ j k') (univ.erase i) (Function.update s i (σ i k)) rfl
  have hprof : (fun j => if j ∈ univ.erase i then σ j k' else Function.update s i (σ i k) j)
      = fun j => σ j (Function.update (fun _ => k') i k j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hprof] at h
  rw [← h]
  exact hi _ x (by simpa using hk)

/-! ### Equilibria with one outcome -/

omit [DecidableEq α] in
/-- An equilibrium stays one when nothing rises above its outcome. -/
lemma nash_mono {g : (∀ i, S i) → α} {π π' : ι → Rank α} {s : ∀ i, S i} (h : Nash g π s)
    (hm : ∀ j z, (π' j).1 z < (π' j).1 (g s) → (π j).1 z < (π j).1 (g s)) : Nash g π' s :=
  fun j t hp => h j t (hm j _ hp)

/-- **Strategy-proofness from equilibria with one outcome.** If F gives the outcome of every
equilibrium and every profile has one, F is strategy-proof: a gain by misreporting r would be
refuted at the ranking with the misreported outcome first and the true one second. -/
theorem sp_of_nash {g : (∀ i, S i) → α} {F : (ι → Rank α) → α}
    (hex : ∀ π, ∃ s, Nash g π s) (hF : ∀ π s, Nash g π s → g s = F π) : SP F := by
  intro π i r hlt
  have hxy : F (Function.update π i r) ≠ F π := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  obtain ⟨s0, h0⟩ := hex π
  obtain ⟨s1, h1⟩ := hex (Function.update π i r)
  have e0 := hF _ _ h0
  have e1 := hF _ _ h1
  let π' := Function.update π i (lift (F (Function.update π i r)) (F π) (π i))
  -- from the truthful profile: only the misreported outcome lies above the true one for i in
  -- the new ranking, and it did before
  have hN0 : Nash g π' s0 := by
    apply nash_mono h0
    intro j z hz
    rw [e0] at hz ⊢
    by_cases hj : j = i
    · subst hj
      simp only [π', Function.update_self] at hz
      have hzy : z = F (Function.update π j r) := lift_lt_snd hxy hz
      rw [hzy]; exact hlt
    · simpa [π', hj] using hz
  -- from the misreport: the misreported outcome is on top of the new ranking
  have hN1 : Nash g π' s1 := by
    apply nash_mono h1
    intro j z hz
    rw [e1] at hz ⊢
    by_cases hj : j = i
    · subst hj
      simp only [π', Function.update_self] at hz
      exact absurd hz (not_lt_top (lift_top _ _ _) z)
    · simpa [π', hj] using hz
  exact hxy (e1.symm.trans ((hF _ _ hN1).trans ((hF _ _ hN0).symm.trans e0)))

/-- **Equilibria with one outcome, any finite set of at least three outcomes.** If every profile
of rankings has an equilibrium, all equilibria of a profile have one outcome, and g is onto, the
outcome of every equilibrium is the top of one player's ranking. -/
theorem nash [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (g : (∀ i, S i) → α)
    (honto : ∀ x, ∃ s, g s = x) (hex : ∀ π, ∃ s, Nash g π s)
    (huniq : ∀ π s s', Nash g π s → Nash g π s' → g s = g s') :
    ∃ i, ∀ π s, Nash g π s → ∀ x, IsTop (π i) x → g s = x := by
  choose e he using hex
  set F : (ι → Rank α) → α := fun π => g (e π) with hFdef
  have hF : ∀ π s, Nash g π s → g s = F π := fun π s hs => huniq π s (e π) hs (he π)
  have hSP : SP F := sp_of_nash (fun π => ⟨e π, he π⟩) hF
  have hO : Onto F := by
    intro x
    obtain ⟨k, hk⟩ := exists_top x
    obtain ⟨s, hs⟩ := honto x
    have hN : Nash g (fun _ => k) s := by
      intro j t hp
      rw [hs] at hp
      exact not_lt_top hk _ hp
    exact ⟨fun _ => k, by rw [← hF _ s hN, hs]⟩
  obtain ⟨i, hi⟩ := gs h3 hSP hO
  exact ⟨i, fun π s hs x hx => by rw [hF π s hs, hi π x hx]⟩

omit [DecidableEq α] in
/-- Among the outcomes some strategy of player i is a best reply. -/
lemma exists_best (g : (∀ i, S i) → α) (i : ι) (k : Rank α) (s : ∀ i, S i) :
    ∃ t : S i, ∀ t' : S i, ¬ k.1 (g (Function.update s i t')) < k.1 (g (Function.update s i t)) := by
  classical
  have hne : ∃ n, ∃ t : S i, k.1 (g (Function.update s i t)) = n := ⟨_, s i, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hne
  refine ⟨t, fun t' hp => ?_⟩
  have hlt : k.1 (g (Function.update s i t')) < Nat.find hne := by
    rw [← ht]; exact hp
  exact Nat.find_min hne hlt ⟨t', rfl⟩

/-- If the outcome of every equilibrium is player i's top, player i can reach every outcome
against everything. -/
theorem reaches [Fintype α] (g : (∀ i, S i) → α) (i : ι)
    (hi : ∀ π s, Nash g π s → ∀ x, IsTop (π i) x → g s = x) : Reaches g i := by
  intro s x
  obtain ⟨k, hk⟩ := exists_top x
  obtain ⟨t, ht⟩ := exists_best g i k s
  obtain ⟨k', hk'⟩ := exists_top (g (Function.update s i t))
  refine ⟨t, ?_⟩
  have hN : Nash g (Function.update (fun _ => k') i k) (Function.update s i t) := by
    intro j u
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_idem]
      exact ht u
    · rw [Function.update_of_ne hj]
      exact not_lt_top hk' _
  exact hi _ _ hN x (by simpa using hk)

end WindingToDiagonalMany
