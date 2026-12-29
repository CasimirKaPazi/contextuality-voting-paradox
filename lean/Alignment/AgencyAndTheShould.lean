module

public import Mathlib

@[expose] public section

/-!
# Agency and the should

The statements of *Agency and the Should* (`notes/alignment/agency-and-the-should.md`).

A reason is what somebody wants, as far as it speaks for or against an action. An answer says for every
reason whether it counts. The proofs are short. What carries the argument is in the definitions, and whether
they mean what the words mean is not something Lean can check.

* `no_objection_heard`, `nobody_objects_iff` (Proposition 1): no answer hears an objection against itself,
  and nobody is left to object exactly when everything counts.
* `three_ways` (Proposition 2): nothing counts, a line is drawn, or everything counts.
* `left_out_only_if_shown`, `open_agent_is_responsible` (Proposition 3): an agent that asks openly leaves a
  reason out only where a justification has been shown. `egoist_is_consistent`, `inert_is_consistent`:
  neither condition can be dropped. `open_means_exchangeable`: where nothing has been shown, any two reasons
  can be exchanged.
* `mine_supports_both`, `mine_shows_nothing` (Proposition 4): "it is mine" supports a line and its opposite.
* `only_me_conflict` (Section 7): two requests to be the only one who counts cannot both be met.
* `equal_shares_iff`, `returned_iff`, `alone_owes_everyone`, `without_influence` (Proposition 6): what equal
  shares in what comes about ask for, also where others regard nobody.

Proposition 5 is Theorem 10 of *Runs, Models and Grounds of a Loop* for the loop that returns what one brings
to it (`fixed_of_stationary` and `fixed_unique` in `Loops/GroundedLoop.lean`).
-/

namespace AgencyAndTheShould

/-! ### What counts -/

section answers

variable {Reason : Type*}

/-- Nothing counts. -/
def NothingCounts (counts : Reason → Prop) : Prop := ∀ reason, ¬ counts reason

/-- Some reasons count and others do not. -/
def DrawsLine (counts : Reason → Prop) : Prop :=
  ∃ included excluded, counts included ∧ ¬ counts excluded

/-- Everything counts. -/
def AllCount (counts : Reason → Prop) : Prop := ∀ reason, counts reason

/-- What an answer leaves out would object to it. -/
def WouldObject (counts : Reason → Prop) (reason : Reason) : Prop := ¬ counts reason

/-- An objection is heard if the reason behind it counts. -/
def IsHeard (counts : Reason → Prop) (reason : Reason) : Prop := counts reason

/-- **Proposition 1.** No answer hears an objection against itself. -/
theorem no_objection_heard (counts : Reason → Prop) :
    ¬ ∃ reason, WouldObject counts reason ∧ IsHeard counts reason :=
  fun ⟨_, leftOut, heard⟩ => leftOut heard

/-- **Proposition 1.** Nobody is left to object exactly when everything counts. -/
theorem nobody_objects_iff (counts : Reason → Prop) :
    (¬ ∃ reason, WouldObject counts reason) ↔ AllCount counts :=
  ⟨fun nobody reason => Classical.byContradiction fun leftOut => nobody ⟨reason, leftOut⟩,
   fun all ⟨reason, leftOut⟩ => leftOut (all reason)⟩

/-- **Proposition 2.** There are three ways to answer, and no fourth. -/
theorem three_ways (counts : Reason → Prop) :
    NothingCounts counts ∨ DrawsLine counts ∨ AllCount counts := by
  by_cases somethingCounts : ∃ reason, counts reason
  · by_cases somethingLeftOut : ∃ reason, ¬ counts reason
    · obtain ⟨included, hin⟩ := somethingCounts
      obtain ⟨excluded, hex⟩ := somethingLeftOut
      exact Or.inr (Or.inl ⟨included, excluded, hin, hex⟩)
    · exact Or.inr (Or.inr ((nobody_objects_iff counts).1 somethingLeftOut))
  · exact Or.inl fun reason h => somethingCounts ⟨reason, h⟩

/-- Something counts, and what is done follows from it. -/
def ActsAsAgent (counts : Reason → Prop) : Prop := ∃ reason, counts reason

/-- No line without a justification. `shown a b`: it has been shown why `a` should count and `b` not. -/
def AsksOpenly (shown : Reason → Reason → Prop) (counts : Reason → Prop) : Prop :=
  ∀ included excluded, counts included → ¬ counts excluded → shown included excluded

/-- What others want counts. `fromOthers` marks the wants of others. -/
def Responsible (fromOthers counts : Reason → Prop) : Prop :=
  ∀ reason, fromOthers reason → counts reason

variable {shown : Reason → Reason → Prop} {counts : Reason → Prop}

/-- **Proposition 3**, the default: what does not count has been shown not to. -/
theorem left_out_only_if_shown (agent : ActsAsAgent counts) (openly : AsksOpenly shown counts)
    (reason : Reason) : counts reason ∨ ∃ included, counts included ∧ shown included reason := by
  obtain ⟨included, hin⟩ := agent
  by_cases h : counts reason
  · exact Or.inl h
  · exact Or.inr ⟨included, hin, openly included reason hin h⟩

/-- **Proposition 3.** As long as nothing has been shown against others, what they want counts. -/
theorem open_agent_is_responsible {fromOthers : Reason → Prop}
    (nothingShown : ∀ included excluded, fromOthers excluded → ¬ shown included excluded)
    (agent : ActsAsAgent counts) (openly : AsksOpenly shown counts) :
    Responsible fromOthers counts := by
  intro reason other
  rcases left_out_only_if_shown agent openly reason with h | ⟨included, _, h⟩
  · exact h
  · exact absurd h (nothingShown included reason other)

/-- Where nothing has been shown, any two reasons can be exchanged. For voters this is anonymity. -/
theorem open_means_exchangeable (nothingShown : ∀ a b, ¬ shown a b) (openly : AsksOpenly shown counts)
    (a b : Reason) : counts a ↔ counts b :=
  ⟨fun ha => Classical.byContradiction fun hb => nothingShown a b (openly a b ha hb),
   fun hb => Classical.byContradiction fun ha => nothingShown b a (openly b a hb ha)⟩

/-- **Proposition 3**, asking openly cannot be dropped. `true` is one's own want, `false` that of another:
an egoist is an agent, leaves the other out and does not contradict itself. -/
theorem egoist_is_consistent :
    ∃ counts : Bool → Prop, ActsAsAgent counts ∧ ¬ Responsible (· = false) counts :=
  ⟨(· = true), ⟨true, rfl⟩, fun h => Bool.noConfusion (h false rfl)⟩

/-- **Proposition 3**, being an agent cannot be dropped: a being for which nothing counts draws no line, and
the other is left out all the same. -/
theorem inert_is_consistent (shown : Bool → Bool → Prop) :
    ∃ counts : Bool → Prop, AsksOpenly shown counts ∧ ¬ Responsible (· = false) counts :=
  ⟨fun _ => False, fun _ _ h => h.elim, fun h => h false rfl⟩

end answers

/-! ### "It is mine" -/

section mine

variable {Reason Being : Type*}

/-- "It is mine", said by `speaker`: the first want is the speaker's own, the second is not. -/
def SaysMine (owner : Reason → Being) (speaker : Being) (a b : Reason) : Prop :=
  owner a = speaker ∧ owner b ≠ speaker

/-- **Proposition 4.** Between wants of different owners it can be said in both directions. -/
theorem mine_supports_both (owner : Reason → Being) {a b : Reason} (h : owner a ≠ owner b) :
    (∃ speaker, SaysMine owner speaker a b) ∧ ∃ speaker, SaysMine owner speaker b a :=
  ⟨⟨owner a, rfl, h.symm⟩, owner b, rfl, h⟩

/-- **Proposition 4.** If it were a justification whoever says it, and no justification supported a line and
its opposite, all wants would have one owner. -/
theorem mine_shows_nothing (owner : Reason → Being) (shown : Reason → Reason → Prop)
    (oneWay : ∀ a b, shown a b → ¬ shown b a)
    (whoeverSaysIt : ∀ speaker a b, SaysMine owner speaker a b → shown a b) (a b : Reason) :
    owner a = owner b := by
  by_contra h
  obtain ⟨⟨s, hs⟩, t, ht⟩ := mine_supports_both owner h
  exact oneWay a b (whoeverSaysIt s a b hs) (whoeverSaysIt t b a ht)

/-- Two requests to be the only one who counts cannot both be met. -/
theorem only_me_conflict {first second : Being} (different : first ≠ second) (counts : Being → Prop)
    (onlyFirst : ∀ being, counts being ↔ being = first)
    (onlySecond : ∀ being, counts being ↔ being = second) : False :=
  different ((onlySecond first).1 ((onlyFirst first).2 rfl))

end mine

/-! ### Shares in what comes about -/

section shares

variable {Participant : Type*} [Fintype Participant]

/-- Participant `i` decides with chance `influence i`. `follows i j` is the part of this chance in which `i`
then follows the want of `j`, which may be `i` itself. -/
structure Spends (influence : Participant → ℝ) (follows : Participant → Participant → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ follows i j
  total : ∀ i, ∑ j, follows i j = influence i

/-- The share of a want: the chance that it is the one that is followed. -/
def share (follows : Participant → Participant → ℝ) (j : Participant) : ℝ := ∑ i, follows i j

variable {influence : Participant → ℝ} {follows : Participant → Participant → ℝ}

/-- The shares add up to the influence there is. -/
theorem sum_share (h : Spends influence follows) : ∑ j, share follows j = ∑ i, influence i := by
  unfold share
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h.total i

/-- If all shares are equal, each is one part in n of the influence there is. -/
theorem card_mul_share (h : Spends influence follows)
    (equal : ∀ i j, share follows i = share follows j) (j : Participant) :
    Fintype.card Participant * share follows j = ∑ i, influence i := by
  rw [← sum_share h, Finset.sum_congr rfl fun i _ => equal i j, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- **Proposition 6, item 1.** Let `kept i` be the part of its influence that `i` insists on keeping for its
own want. All shares can be made equal exactly if nobody insists on more than 1/n. In the proof what is left
goes where something is missing, `1/n - kept j` to `j`, everyone giving in proportion to what they have left. -/
theorem equal_shares_iff (influence kept : Participant → ℝ) (influence_sum : ∑ i, influence i = 1)
    (kept_nonneg : ∀ i, 0 ≤ kept i) (kept_le : ∀ i, kept i ≤ influence i) :
    (∃ follows, Spends influence follows ∧ (∀ i, kept i ≤ follows i i) ∧
        ∀ i j, share follows i = share follows j) ↔
      ∀ i, kept i ≤ 1 / Fintype.card Participant := by
  classical
  constructor
  · rintro ⟨follows, h, own, equal⟩ i
    have card_pos : (0 : ℝ) < Fintype.card Participant :=
      Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
    have own_le : follows i i ≤ share follows i :=
      Finset.single_le_sum (f := fun k => follows k i) (fun k _ => h.nonneg k i) (Finset.mem_univ i)
    rw [le_div_iff₀ card_pos, mul_comm, ← influence_sum, ← card_mul_share h equal i]
    exact mul_le_mul_of_nonneg_left ((own i).trans own_le) card_pos.le
  · intro kept_le_share
    have nonempty : Nonempty Participant := by
      by_contra empty
      rw [not_nonempty_iff] at empty
      rw [Finset.univ_eq_empty, Finset.sum_empty] at influence_sum
      exact zero_ne_one influence_sum
    have card_ne : (Fintype.card Participant : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    -- what is missing to an equal share, and what is left to give
    set missing : Participant → ℝ := fun j => 1 / Fintype.card Participant - kept j with missing_def
    set rest : ℝ := 1 - ∑ i, kept i with rest_def
    have missing_nonneg : ∀ j, 0 ≤ missing j := fun j => sub_nonneg.2 (kept_le_share j)
    have sum_missing : ∑ j, missing j = rest := by
      rw [missing_def, rest_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one_div_cancel card_ne]
    have sum_left : ∑ i, (influence i - kept i) = rest := by
      rw [Finset.sum_sub_distrib, influence_sum]
    have rest_nonneg : 0 ≤ rest := sum_missing ▸ Finset.sum_nonneg fun j _ => missing_nonneg j
    -- if nothing is left, everyone keeps everything, and that is the equal share
    have left_mul : ∀ i, (influence i - kept i) * (rest / rest) = influence i - kept i := by
      intro i
      by_cases h : rest = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (kept_le k)).1
          (sum_left.trans h) i (Finset.mem_univ i)
        rw [this, zero_mul]
      · rw [div_self h, mul_one]
    have missing_mul : ∀ j, rest / rest * missing j = missing j := by
      intro j
      by_cases h : rest = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => missing_nonneg k).1
          (sum_missing.trans h) j (Finset.mem_univ j)
        rw [this, mul_zero]
      · rw [div_self h, one_mul]
    -- everyone keeps what they insist on and gives the rest in proportion to what is missing
    let follows : Participant → Participant → ℝ := fun i j =>
      (if i = j then kept i else 0) + (influence i - kept i) * (missing j / rest)
    have given_nonneg : ∀ i j, 0 ≤ (influence i - kept i) * (missing j / rest) := fun i j =>
      mul_nonneg (sub_nonneg.2 (kept_le i)) (div_nonneg (missing_nonneg j) rest_nonneg)
    have own_nonneg : ∀ i j, 0 ≤ if i = j then kept i else 0 := by
      intro i j
      split_ifs
      · exact kept_nonneg i
      · exact le_rfl
    have share_eq : ∀ j, share follows j = 1 / Fintype.card Participant := by
      intro j
      calc share follows j
          = ∑ i, (if i = j then kept i else 0) + ∑ i, (influence i - kept i) * (missing j / rest) :=
            Finset.sum_add_distrib
        _ = kept j + rest * (missing j / rest) := by
            rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ← Finset.sum_mul, sum_left]
        _ = kept j + rest / rest * missing j := by ring
        _ = 1 / Fintype.card Participant := by rw [missing_mul, missing_def]; ring
    refine ⟨follows, ⟨fun i j => add_nonneg (own_nonneg i j) (given_nonneg i j), fun i => ?_⟩,
      fun i => ?_, fun i j => (share_eq i).trans (share_eq j).symm⟩
    · calc ∑ j, follows i j
          = ∑ j, (if i = j then kept i else 0) + ∑ j, (influence i - kept i) * (missing j / rest) :=
            Finset.sum_add_distrib
        _ = kept i + (influence i - kept i) * (rest / rest) := by
            rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum,
              ← Finset.sum_div, sum_missing]
        _ = influence i := by rw [left_mul]; ring
    · calc kept i = if i = i then kept i else 0 := (ite_eq_left rfl).symm
        _ ≤ follows i i := le_add_of_nonneg_right (given_nonneg i i)

/-- **Proposition 6, item 2.** With equal influence all shares are equal exactly when each receives from the
others, in total, what it gives them. -/
theorem returned_iff [DecidableEq Participant] (h : Spends influence follows) (each : ℝ)
    (sameInfluence : ∀ i, influence i = each) :
    (∀ i j, share follows i = share follows j) ↔
      ∀ j, ∑ i ∈ Finset.univ.erase j, follows i j = ∑ k ∈ Finset.univ.erase j, follows j k := by
  have received : ∀ j, follows j j + ∑ i ∈ Finset.univ.erase j, follows i j = share follows j :=
    fun j => Finset.add_sum_erase _ (fun i => follows i j) (Finset.mem_univ j)
  have given : ∀ j, follows j j + ∑ k ∈ Finset.univ.erase j, follows j k = each :=
    fun j => (Finset.add_sum_erase _ (fun k => follows j k) (Finset.mem_univ j)).trans
      ((h.total j).trans (sameInfluence j))
  constructor
  · intro equal j
    have card_ne : (Fintype.card Participant : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨j⟩).ne'
    have total := card_mul_share h equal j
    rw [Finset.sum_congr rfl fun i _ => sameInfluence i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at total
    have := mul_left_cancel₀ card_ne total
    linarith [received j, given j]
  · intro returned i j
    linarith [received i, given i, returned i, received j, given j, returned j]

/-- **Proposition 6, item 3.** If one participant decides alone, the share of every want is what this one
gives it, whatever the others would do. -/
theorem alone_owes_everyone (h : Spends influence follows) (k : Participant)
    (alone : ∀ i, i ≠ k → influence i = 0) (j : Participant) : share follows j = follows k j := by
  refine Finset.sum_eq_single k (fun i _ hi => ?_) fun hk => absurd (Finset.mem_univ k) hk
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h.nonneg i j).1
    ((h.total i).trans (alone i hi)) j (Finset.mem_univ j)

/-- **Proposition 6, item 4.** The share of one without influence is what the others give it. -/
theorem without_influence [DecidableEq Participant] (h : Spends influence follows) (j : Participant)
    (noInfluence : influence j = 0) : share follows j = ∑ i ∈ Finset.univ.erase j, follows i j := by
  have own : follows j j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h.nonneg j k).1
    ((h.total j).trans noInfluence) j (Finset.mem_univ j)
  rw [share, ← Finset.add_sum_erase _ (fun i => follows i j) (Finset.mem_univ j), own, zero_add]

end shares

end AgencyAndTheShould
