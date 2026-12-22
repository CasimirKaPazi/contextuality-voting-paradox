module

public import Mathlib
public import Alignment.RulesAndExceptions

@[expose] public section

/-!
# Calling the wider group

The statements of *Calling the Wider Group* (`notes/alignment/calling-the-wider-group.md`).

A smaller group settles something, `x i` being what the settlement is worth to `i`. Everyone in the wider
group may call it up, and `w i` is what `i` has from the wider group's decision. The settlement stands if
nobody has more from calling.

* `result_floor` (Proposition 2): everyone ends with at least `w i`, whatever was settled.
  `stands_eq`: if the wider decision cannot be improved on, a settlement that stands gives everyone
  exactly the same.
* `insiders_only`: if only the members of the smaller group may call, an outsider can end below.
* `climb_floor`, `climb_step` (Proposition 2, item 3): the same through any number of levels; each lower level
  that may settle first takes nothing from anyone.
* `no_competence` (Proposition 1): for every computable assignment of cases to levels there is a case in
  which the level assigned does harm, though all levels from some point on do none.
* `called`, `uncalled` (Proposition 3): one who has seen the harm is enough once they are heard, and a
  harm that nobody has seen is not called up.
-/

namespace CallingTheWiderGroup

section settle

variable {ι : Type*}

/-- Nobody has more from calling the wider group. -/
def Stands (x w : ι → ℚ) : Prop := ∀ i, w i ≤ x i

open Classical in
/-- What everyone ends with: the settlement if it stands, otherwise the wider group's decision. -/
noncomputable def result (x w : ι → ℚ) : ι → ℚ := if Stands x w then x else w

/-- **Proposition 2**, the floor. -/
theorem result_floor (x w : ι → ℚ) (i : ι) : w i ≤ result x w i := by
  unfold result; split_ifs with h
  · exact h i
  · exact le_rfl

/-- **Proposition 2**: if the wider decision `w` cannot be improved on by `x`, a settlement `x` that stands
gives everyone exactly what the wider group would have. -/
theorem stands_eq (x w : ι → ℚ) (h : Stands x w)
    (hw : ¬ ((∀ i, w i ≤ x i) ∧ ∃ i, w i < x i)) : x = w := by
  funext i
  by_contra hne
  exact hw ⟨h, i, lt_of_le_of_ne (h i) (Ne.symm hne)⟩

/-- If only members of the smaller group may call: four participants, the group of the first two settles
for 2/5 each, the outsiders hold 0, and the wider group would give everyone 1/4. No member calls. -/
theorem insiders_only : ∃ x w : Fin 4 → ℚ, (∀ i < 2, w i ≤ x i) ∧ ∃ i, x i < w i :=
  ⟨![2/5, 2/5, 0, 0], fun _ => 1/4, by decide +kernel, 2, by decide +kernel⟩

/-- Several levels: `l` lists what the levels would settle for, the smallest first, and `w` is the decision
of the widest. Each settlement stands if nobody has more from what calling leads to. -/
noncomputable def climb (l : List (ι → ℚ)) (w : ι → ℚ) : ι → ℚ := l.foldr result w

/-- **Proposition 2, item 3**: a level put in below takes nothing from anyone. -/
theorem climb_step (x : ι → ℚ) (l : List (ι → ℚ)) (w : ι → ℚ) (i : ι) :
    climb l w i ≤ climb (x :: l) w i := result_floor _ _ i

/-- **Proposition 2, item 3**, the floor through all levels. -/
theorem climb_floor (l : List (ι → ℚ)) (w : ι → ℚ) (i : ι) : w i ≤ climb l w i := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (climb_step x l w i)

end settle

section levels

open RulesAndExceptions Nat.Partrec

/-- **Proposition 1.** `d k` is how far level `k` thinks, without a bound over all levels, and `k c` the
level to which the case `c` is assigned beforehand. -/
theorem no_competence (d : ℕ → ℕ) (hd : Computable d) (hm : Monotone d) (hu : ∀ n, ∃ k, n ≤ d k)
    (k : Code → ℕ) (hk : Computable k) :
    ∃ c, Harm c (think (d (k c)) c) ∧ ∃ K, ∀ j ≥ K, ¬ Harm c (think (d j) c) := by
  obtain ⟨c, h1, h2⟩ := exists_case _ (think_computable _ (hd.comp hk))
  obtain ⟨N, hN⟩ := think_right c ⟨_, h2⟩
  obtain ⟨K, hK⟩ := hu N
  exact ⟨c, h1, K, fun j hj => hN _ (hK.trans (hm hj))⟩

/-- **Proposition 3**: if one member has seen that acting does harm, a group that takes this up does no
harm, provided that one of the two choices does none. -/
theorem called {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (n : ι → ℕ) (c : Code)
    (h : ∃ i ∈ s, seen (n i) c = true) (hb : ∃ b, ¬ Harm c b) :
    ¬ Harm c (think (s.sup' hs n) c) := by
  have hseen := (pooled s hs n c).1 h
  have ht : think (s.sup' hs n) c = false := by simp [think, hseen]
  rw [ht]
  obtain ⟨b, hb⟩ := hb
  cases b
  · exact hb
  · exact absurd ((harm_iff_seen c).2 ⟨_, hseen⟩) hb

/-- **Proposition 3**: what no member has seen, the group does not see. -/
theorem uncalled {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (n : ι → ℕ) (c : Code)
    (h : ¬ ∃ i ∈ s, seen (n i) c = true) : think (s.sup' hs n) c = true := by
  rw [pooled s hs n c] at h
  simpa [think] using h

end levels

end CallingTheWiderGroup
