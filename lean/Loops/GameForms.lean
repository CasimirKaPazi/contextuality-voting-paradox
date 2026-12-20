/-
  Section 9a of *Loops inside a System* (`notes/loops/loops-in-systems.md`): game
  forms with any strategy sets and three outcomes, over the product of the
  players' loops of rankings.

  A game form g sends a profile of strategies to one of three outcomes; rankings
  are the positions on the hexagon of `GlobalFormSP.lean`.

  * `gibbard3`: if g takes all three outcomes and every player has a dominant
    strategy at every ranking, some player forces every outcome. This is
    `WindingToDiagonal.gibbard3` without the assumption that strategies are
    rankings; the proof is the same.
  * `nash_mono`: an equilibrium stays one when nothing rises above its outcome.
  * `swap_of_nash`: if every profile of rankings has an equilibrium and all
    equilibria of a profile have one outcome, a step of one player's ranking
    keeps the outcome or makes the permitted move.
  * `loopSP`: a walk of permitted moves around one player's loop is
    strategy-proof.
  * `nash3`: under the same assumptions, if g takes all three outcomes, the
    outcome of every equilibrium is one player's top (from `GlobalFormSP.gs`).
  * `reaches`: that player can reach every outcome against every profile of the
    others' strategies.

  * `forces_two`: with two players, if every profile of rankings has an
    equilibrium, that player has for every outcome a strategy that forces it.

  What is not here: more than three outcomes, and rankings with ties.
-/

module

public import Loops.WindingToDiagonal

@[expose] public section

open Finset GlobalForm GlobalFormSP

namespace GameForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}

/-- For player i with ranking k, the strategy t is a best reply to everything. -/
def Dominant (g : (∀ i, S i) → Fin 3) (i : ι) (k : Fin 6) (t : S i) : Prop :=
  ∀ (s : ∀ i, S i) (t' : S i), ¬ pref k (g (Function.update s i t')) (g (Function.update s i t))

/-- Player i has, for every outcome, a strategy that produces it whatever the others do. -/
def Forces (g : (∀ i, S i) → Fin 3) (i : ι) : Prop :=
  ∀ x, ∃ t : S i, ∀ s : ∀ i, S i, g (Function.update s i t) = x

/-- Player i can reach every outcome against every profile of the others. -/
def Reaches (g : (∀ i, S i) → Fin 3) (i : ι) : Prop :=
  ∀ (s : ∀ i, S i) (x : Fin 3), ∃ t : S i, g (Function.update s i t) = x

/-- At the rankings π no player gains by changing its own strategy. -/
def Nash (g : (∀ i, S i) → Fin 3) (π : ι → Fin 6) (s : ∀ i, S i) : Prop :=
  ∀ (i : ι) (t : S i), ¬ pref (π i) (g (Function.update s i t)) (g s)

/-! ### Dominant strategies -/

omit [Fintype ι] in
/-- If the outcome is the top of k and the players of T change to strategies dominant at k, the
outcome stays. -/
theorem stay {g : (∀ i, S i) → Fin 3} {σ : ∀ i, Fin 6 → S i} {k : Fin 6}
    (hσ : ∀ i, Dominant g i k (σ i k)) (T : Finset ι) (s : ∀ i, S i) (hs : g s = top k) :
    g (fun j => if j ∈ T then σ j k else s j) = top k := by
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
    exact WindingToDiagonal.eq_top_of_not_pref k _ h

/-- **Gibbard's theorem for three outcomes and any strategy sets, from the degree.** -/
theorem gibbard3 (g : (∀ i, S i) → Fin 3) (honto : ∀ x, ∃ s, g s = x)
    (hdom : ∀ i k, ∃ t, Dominant g i k t) : ∃ i, Forces g i := by
  choose σ hσ using hdom
  set G' : (ι → Fin 6) → Fin 3 := fun π => g (fun j => σ j (π j)) with hG'
  have hset : ∀ (π : ι → Fin 6) (i : ι) (r : Fin 6),
      (fun j => σ j (setS {i} r π j)) = Function.update (fun j => σ j (π j)) i (σ i r) := by
    intro π i r
    funext j
    by_cases hj : j = i
    · subst hj; simp [setS]
    · simp [setS, hj]
  have hSP : SP G' := by
    intro π i r
    have h := hσ i (π i) (fun j => σ j (π j)) (σ i r)
    have hself : Function.update (fun j => σ j (π j)) i (σ i (π i)) = fun j => σ j (π j) :=
      Function.update_eq_self i (fun j => σ j (π j))
    rw [hself] at h
    show ¬ pref (π i) (g (fun j => σ j (setS {i} r π j))) (g (fun j => σ j (π j)))
    rw [hset]
    exact h
  have hU : UnanimousSP G' := by
    intro k
    obtain ⟨s, hs⟩ := honto (top k)
    have h := stay (fun i => hσ i k) univ s hs
    simpa [hG'] using h
  obtain ⟨i, hi⟩ := gs hSP hU
  refine ⟨i, fun x => ?_⟩
  obtain ⟨k, hk⟩ := WindingToDiagonal.exists_top x
  refine ⟨σ i k, fun s => ?_⟩
  -- whatever the others do, move them to strategies dominant for the outcome that occurs
  obtain ⟨k', hk'⟩ := WindingToDiagonal.exists_top (g (Function.update s i (σ i k)))
  have h := stay (fun j => hσ j k') (univ.erase i) (Function.update s i (σ i k)) hk'.symm
  have hprof : (fun j => if j ∈ univ.erase i then σ j k' else Function.update s i (σ i k) j)
      = fun j => σ j (setS {i} k (fun _ => k') j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [setS]
    · simp [setS, hj]
  rw [hprof] at h
  have h2 : G' (setS {i} k fun _ => k') = top k := by
    rw [hi, setS_apply_self]
  have h3 : G' (setS {i} k fun _ => k') = top k' := h
  rw [← hk, ← h2, h3, hk']

/-! ### Equilibria with one outcome -/

omit [Fintype ι] in
/-- An equilibrium stays one when nothing rises above its outcome. -/
lemma nash_mono {g : (∀ i, S i) → Fin 3} {π π' : ι → Fin 6} {s : ∀ i, S i} (h : Nash g π s)
    (hm : ∀ j x, pref (π' j) x (g s) → pref (π j) x (g s)) : Nash g π' s :=
  fun j t hp => h j t (hm j _ hp)

/-- Step k lowers only `mvFrom k`. -/
lemma keep_fin : ∀ (k : Fin 6) (z x : Fin 3), z ≠ mvFrom k → pref (k + 1) x z → pref k x z := by
  decide

/-- Step k backwards lowers only `mvTo k`. -/
lemma back_fin : ∀ (k : Fin 6) (w x : Fin 3), w ≠ mvTo k → pref k x w → pref (k + 1) x w := by
  decide

lemma top_best : ∀ (k : Fin 6) (x : Fin 3), ¬ pref k x (top k) := by decide

def LoopSP (w : Fin 6 → Fin 3) : Prop :=
  (∀ k : Fin 6, Perm k (w k) (w (k + 1))) → ∀ k r : Fin 6, ¬ pref k (w r) (w k)

instance (w : Fin 6 → Fin 3) : Decidable (LoopSP w) := by unfold LoopSP; infer_instance

lemma loopSP_all : ∀ w0 w1 w2 w3 w4 w5 : Fin 3, LoopSP (mk6 w0 w1 w2 w3 w4 w5) := by
  decide +kernel

/-- A walk of permitted moves around one player's loop is strategy-proof. -/
theorem loopSP (w : Fin 6 → Fin 3) : LoopSP w := by
  have h := loopSP_all (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  have e : mk6 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) = w := by
    funext k
    fin_cases k <;> rfl
  rwa [e] at h

omit [Fintype ι] in
/-- **The swap rule from equilibria.** If F gives the outcome of every equilibrium, a step of one
player's ranking keeps F or makes the permitted move. -/
theorem swap_of_nash {g : (∀ i, S i) → Fin 3} {F : (ι → Fin 6) → Fin 3}
    (hex : ∀ π, ∃ s, Nash g π s) (hF : ∀ π s, Nash g π s → g s = F π)
    (i : ι) (d : ι → Fin 6) (k : Fin 6) :
    Perm k (F (setS {i} k d)) (F (setS {i} (k + 1) d)) := by
  obtain ⟨s0, h0⟩ := hex (setS {i} k d)
  obtain ⟨s1, h1⟩ := hex (setS {i} (k + 1) d)
  have e0 := hF _ _ h0
  have e1 := hF _ _ h1
  by_cases hz : F (setS {i} k d) = mvFrom k
  · by_cases hw : F (setS {i} (k + 1) d) = mvTo k
    · exact Or.inr ⟨hz, hw⟩
    · left
      have hN : Nash g (setS {i} k d) s1 := by
        apply nash_mono h1
        intro j x hp
        by_cases hj : j = i
        · subst hj
          rw [setS_apply_self] at hp ⊢
          rw [e1] at hp ⊢
          exact back_fin k _ x hw hp
        · simpa [setS, hj] using hp
      rw [← e1, hF _ _ hN]
  · left
    have hN : Nash g (setS {i} (k + 1) d) s0 := by
      apply nash_mono h0
      intro j x hp
      by_cases hj : j = i
      · subst hj
        rw [setS_apply_self] at hp ⊢
        rw [e0] at hp ⊢
        exact keep_fin k _ x hz hp
      · simpa [setS, hj] using hp
    rw [← e0, hF _ _ hN]

/-- **Equilibria with one outcome, three outcomes.** If every profile of rankings has an
equilibrium, all equilibria of a profile have one outcome, and all three outcomes occur, the
outcome of every equilibrium is one player's top. -/
theorem nash3 (g : (∀ i, S i) → Fin 3) (honto : ∀ x, ∃ s, g s = x)
    (hex : ∀ π, ∃ s, Nash g π s)
    (huniq : ∀ π s s', Nash g π s → Nash g π s' → g s = g s') :
    ∃ i, ∀ π s, Nash g π s → g s = top (π i) := by
  choose e he using hex
  set F : (ι → Fin 6) → Fin 3 := fun π => g (e π) with hFdef
  have hF : ∀ π s, Nash g π s → g s = F π := fun π s hs => huniq π s (e π) hs (he π)
  have hSP : SP F := by
    intro π i r
    have h := loopSP (fun k => F (setS {i} k π))
      (fun k => swap_of_nash (fun π => ⟨e π, he π⟩) hF i π k) (π i) r
    have hself : setS {i} (π i) π = π := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [setS]
      · simp [setS, hj]
    simp only [hself] at h
    exact h
  have hU : UnanimousSP F := by
    intro k
    obtain ⟨s, hs⟩ := honto (top k)
    have hN : Nash g (fun _ => k) s := by
      intro j t hp
      rw [hs] at hp
      exact top_best k _ hp
    rw [← hF _ s hN, hs]
  obtain ⟨i, hi⟩ := gs hSP hU
  exact ⟨i, fun π s hs => by rw [hF π s hs, hi]⟩

omit [Fintype ι] in
/-- Among finitely many outcomes some strategy of player i is a best reply. -/
lemma exists_best (g : (∀ i, S i) → Fin 3) (i : ι) (k : Fin 6) (s : ∀ i, S i) :
    ∃ t : S i, ∀ t' : S i, ¬ pref k (g (Function.update s i t')) (g (Function.update s i t)) := by
  classical
  have hne : ∃ n, ∃ t : S i, rpos k (g (Function.update s i t)) = n := ⟨_, s i, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hne
  refine ⟨t, fun t' hp => ?_⟩
  have hlt : rpos k (g (Function.update s i t')) < Nat.find hne := by
    rw [← ht]; exact hp
  exact Nat.find_min hne hlt ⟨t', rfl⟩

omit [Fintype ι] in
/-- If the outcome of every equilibrium is player i's top, player i can reach every outcome
against everything. -/
theorem reaches (g : (∀ i, S i) → Fin 3) (i : ι)
    (hi : ∀ π s, Nash g π s → g s = top (π i)) : Reaches g i := by
  intro s x
  obtain ⟨k, hk⟩ := WindingToDiagonal.exists_top x
  obtain ⟨t, ht⟩ := exists_best g i k s
  obtain ⟨k', hk'⟩ := WindingToDiagonal.exists_top (g (Function.update s i t))
  refine ⟨t, ?_⟩
  have hN : Nash g (setS {i} k (fun _ => k')) (Function.update s i t) := by
    intro j u
    by_cases hj : j = i
    · subst hj
      rw [setS_apply_self, Function.update_idem]
      exact ht u
    · have : setS {i} k (fun _ => k') j = k' := by simp [setS, hj]
      rw [this, ← hk']
      exact top_best k' _
  rw [hi _ _ hN, setS_apply_self, hk]

lemma exists_last : ∀ x : Fin 3, ∃ k : Fin 6, ∀ y, y ≠ x → pref k y x := by decide

omit [Fintype ι] in
/-- **Theorem 8b (c), the last sentence.** With two players, i and j, if every profile of rankings
has an equilibrium and the outcome of every equilibrium is player i's top, player i forces every
outcome: let i have x on top and j have x last, and play i's part of an equilibrium. -/
theorem forces_two (g : (∀ i, S i) → Fin 3) {i j : ι} (hij : i ≠ j) (h2 : ∀ l, l = i ∨ l = j)
    (hE : ∀ π, ∃ s, Nash g π s) (hi : ∀ π s, Nash g π s → g s = top (π i)) : Forces g i := by
  intro x
  obtain ⟨k, hk⟩ := WindingToDiagonal.exists_top x
  obtain ⟨k', hk'⟩ := exists_last x
  obtain ⟨s, hs⟩ := hE fun l => if l = i then k else k'
  have hx : g s = x := by rw [hi _ _ hs]; simpa using hk
  refine ⟨s i, fun s' => ?_⟩
  have e : Function.update s' i (s i) = Function.update s j (s' j) := by
    funext l
    rcases h2 l with rfl | rfl
    · simp [hij]
    · simp [Ne.symm hij]
  rw [e]
  by_contra hne
  refine hs j (s' j) ?_
  simpa [Ne.symm hij, hx] using hk' _ hne

end GameForms
