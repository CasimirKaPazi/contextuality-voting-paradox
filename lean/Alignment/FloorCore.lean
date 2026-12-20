/-
  *A Floor at Every Stage of a Decision* (`notes/alignment/floor-at-every-stage.md`), Proposition 4:
  CORE's two variants as staged procedures, on `Alignment/FloorStages.lean`.

  Setting. Participants I, alternatives X, and `ideal j`, the lottery that j would enact alone. The state
  is the agreement in force, or, where there is none, the random ballot `rb S` among the participants
  present, S (`st`). At a move history every participant present refuses, calls, or accepts a lottery
  (`Choice`); a participant who was removed can do nothing (`Act`). If someone present calls, the
  call is carried out; if all present accept the same lottery and it is open to them (`menu S`), it
  becomes the agreement in force; otherwise nothing changes. Deliberation has m steps, for any m, and
  ends in a call.

  * `oneShot`: a call without an agreement draws one participant, whose ideal is enacted; with an
    agreement it enacts the agreement. `seq`: a call without an agreement removes one participant
    present, drawn uniformly, and the others go on; `run` is the rest of the removals when the steps
    are used up. The parameter D of `seq` names the sets at which the procedure is cut off; with
    D never true it is the sequential variant.
  * `rb_fair`: the fair call, as a statement about the state.
  * `prop4_one`, `prop4_one_root`: **Proposition 4, part 1**. In the one-shot variant every participant
    has the floor at every history, and the floor at the root is the endowment.
  * `prop4_two_present`: **part 2**, for the participants present: if the procedure is cut off when i is
    removed, i has the floor at every history.
  * `prop4_two_removed`: **part 2**, for those removed: where i is not present and a lottery is open to
    the group that is worse for i than the state, i does not have the floor.

  Not here: the last sentence of part 2, the criterion for groups that are only assumed individually
  rational, which is cited from *CORE and the Formal Results*, Section 3b.
-/
module

public import Mathlib
public import Alignment.FloorStages

@[expose] public section

open Finset CoreDraw

namespace FloorCore

open FloorStages FloorStages.Proc

variable {I X : Type} [DecidableEq I]

/-- What a participant can do: refuse, call, or accept a lottery. -/
inductive Choice (X : Type) : Type
  | refuse
  | call
  | accept (L : X → ℝ)

/-- The actions at the set S of participants present: one who was removed has none but to refuse. -/
def Act (X : Type) (S : Finset I) (i : I) : Type := {c : Choice X // i ∉ S → c = .refuse}

/-- The random ballot among the participants present. -/
noncomputable def rb (ideal : I → X → ℝ) (S : Finset I) : X → ℝ := fun a => avg S fun j => ideal j a

/-- The state: the agreement in force, or the random ballot. -/
noncomputable def st (ideal : I → X → ℝ) (S : Finset I) : Option (X → ℝ) → X → ℝ
  | none => rb ideal S
  | some L => L

/-- All present accept the same lottery, and it is open to them. -/
def Agreed (menu : Finset I → Set (X → ℝ)) (S : Finset I) (b : (i : I) → Act X S i) : Prop :=
  ∃ L ∈ menu S, ∀ i ∈ S, (b i).1 = .accept L

/-- Someone present calls. -/
def Called (S : Finset I) (b : (i : I) → Act X S i) : Prop := ∃ i ∈ S, (b i).1 = .call

/-- The participants present, listed. -/
noncomputable def mem (S : Finset I) (j : Fin S.card) : I := (S.equivFin.symm j : I)

omit [DecidableEq I] in
lemma mem_in (S : Finset I) (j : Fin S.card) : mem S j ∈ S := (S.equivFin.symm j).2

omit [DecidableEq I] in
lemma sum_mem (S : Finset I) (f : I → ℝ) :
    ∑ j : Fin S.card, (S.card : ℝ)⁻¹ * f (mem S j) = avg S f := by
  unfold avg mem
  rw [← mul_sum, S.equivFin.symm.sum_comp fun k : S => f k, sum_coe_sort S f]

/-- **The fair call**: the random ballot is the average of the random ballots after one removal. -/
theorem rb_fair (ideal : I → X → ℝ) {S : Finset I} (hS : 2 ≤ S.card) (a : X) :
    rb ideal S a = ∑ j : Fin S.card, (S.card : ℝ)⁻¹ * rb ideal (S.erase (mem S j)) a := by
  rw [sum_mem S fun k => rb ideal (S.erase k) a]
  exact (avg_erase S (fun j => ideal j a) hS).symm

/-! ### The one-shot variant -/

section OneShot

variable [Fintype I]

/-- A call in the one-shot variant. -/
noncomputable def close (ideal : I → X → ℝ) : Option (X → ℝ) → Proc I X
  | some L => .final L
  | none => .chance (rb ideal univ) (univ : Finset I).card (fun _ => ((univ : Finset I).card : ℝ)⁻¹)
      fun j => .final (ideal (mem univ j))

open Classical in
/-- The one-shot variant, with m steps of deliberation left. -/
noncomputable def oneShot (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) :
    ℕ → Option (X → ℝ) → Proc I X
  | 0, o => close ideal o
  | m + 1, o => .move (st ideal univ o) (Act X univ) fun b =>
      if Called univ b then close ideal o
      else if h : Agreed menu univ b then oneShot ideal menu m (some h.choose)
      else oneShot ideal menu m o

end OneShot

/-! ### The sequential variant -/

/-- The removals that are left when deliberation is over. -/
noncomputable def run (ideal : I → X → ℝ) : ℕ → Finset I → Proc I X
  | 0, S => .final (rb ideal S)
  | n + 1, S => .chance (rb ideal S) S.card (fun _ => (S.card : ℝ)⁻¹)
      fun j => run ideal n (S.erase (mem S j))

open Classical in
/-- The sequential variant, with m steps of deliberation left, the set S present and the agreement o in
    force, cut off at the sets D. -/
noncomputable def seq (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) (D : Finset I → Prop) :
    ℕ → Finset I → Option (X → ℝ) → Proc I X
  | 0, _, some L => .final L
  | 0, S, none => run ideal (S.card - 1) S
  | m + 1, S, o =>
      if D S then .final (st ideal S o)
      else .move (st ideal S o) (Act X S) fun b =>
        if Called S b then
          match o with
          | some L => .final L
          | none =>
            if 2 ≤ S.card then
              .chance (rb ideal S) S.card (fun _ => (S.card : ℝ)⁻¹)
                fun j => seq ideal menu D m (S.erase (mem S j)) none
            else .final (rb ideal S)
        else if h : Agreed menu S b then seq ideal menu D m S (some h.choose)
        else seq ideal menu D m S o

/-! ### Histories at which the two conditions hold -/

variable [Fintype X]

/-- Non-negative probabilities, and at every history fair chance and a safe action of i for u. -/
def Good (i : I) (u : X → ℝ) (t : Proc I X) : Prop :=
  WF t ∧ ∀ s, Sub s t → FairChance s ∧ Safe i u s

omit [DecidableEq I] in
lemma good_final (i : I) (u : X → ℝ) (x : X → ℝ) : Good i u (.final x : Proc I X) := by
  refine ⟨trivial, fun s hs => ?_⟩
  cases hs
  exact ⟨trivial, trivial⟩

omit [DecidableEq I] in
lemma good_chance {i : I} {u : X → ℝ} {x : X → ℝ} {n : ℕ} {p : Fin n → ℝ} {t : Fin n → Proc I X}
    (hp : ∀ j, 0 ≤ p j) (hx : ∀ a, x a = ∑ j, p j * (t j).state a) (h : ∀ j, Good i u (t j)) :
    Good i u (.chance x n p t) := by
  refine ⟨⟨hp, fun j => (h j).1⟩, fun s hs => ?_⟩
  cases hs with
  | refl => exact ⟨hx, trivial⟩
  | chance _ _ _ _ j hs => exact (h j).2 s hs

omit [DecidableEq I] in
lemma good_move {i : I} {u : X → ℝ} {x : X → ℝ} {A : I → Type} {t : ((k : I) → A k) → Proc I X}
    (hs : Safe i u (.move x A t)) (h : ∀ b, Good i u (t b)) : Good i u (.move x A t) := by
  refine ⟨fun b => (h b).1, fun s hs' => ?_⟩
  cases hs' with
  | refl => exact ⟨trivial, hs⟩
  | move _ _ _ b hs' => exact (h b).2 s hs'

lemma Good.floor {i : I} {u : X → ℝ} {t : Proc I X} (h : Good i u t) {s : Proc I X} (hs : Sub s t) :
    HasFloor i u s :=
  floor_of_safe i u s (wf_sub h.1 hs) fun r hr => h.2 r (sub_trans hr hs)

omit [Fintype X] [DecidableEq I] in
/-- One who refuses is not part of an agreement. -/
lemma not_agreed {menu : Finset I → Set (X → ℝ)} {S : Finset I} {b : (i : I) → Act X S i} {i : I}
    (hi : i ∈ S) (hb : (b i).1 = .refuse) : ¬Agreed menu S b := by
  rintro ⟨L, -, h⟩
  have := h i hi
  rw [hb] at this
  cases this

/-! ### Part 1 -/

section One

variable [Fintype I]

omit [Fintype X] [DecidableEq I] in
lemma state_close (ideal : I → X → ℝ) (o : Option (X → ℝ)) :
    (close ideal o).state = st ideal univ o := by cases o <;> rfl

omit [Fintype X] [DecidableEq I] in
lemma state_oneShot (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) (m : ℕ)
    (o : Option (X → ℝ)) : (oneShot ideal menu m o).state = st ideal univ o := by
  cases m with
  | zero => exact state_close ideal o
  | succ m => rfl

omit [DecidableEq I] in
lemma good_close (ideal : I → X → ℝ) (o : Option (X → ℝ)) (i : I) (u : X → ℝ) :
    Good i u (close ideal o) := by
  cases o with
  | some L => exact good_final i u L
  | none =>
    refine good_chance (fun _ => by positivity) (fun a => ?_) fun j => good_final i u _
    exact (sum_mem univ fun k => ideal k a).symm

omit [DecidableEq I] in
lemma good_oneShot (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) (i : I) (u : X → ℝ) :
    ∀ (m : ℕ) (o : Option (X → ℝ)), Good i u (oneShot ideal menu m o)
  | 0, o => good_close ideal o i u
  | m + 1, o => by
    refine good_move ⟨⟨.refuse, fun _ => rfl⟩, fun b hb => ?_⟩ fun b => ?_
    · have hr : (b i).1 = .refuse := by rw [hb]
      dsimp only
      split_ifs with h1 h2
      · rw [state_close]
      · exact absurd h2 (not_agreed (mem_univ i) hr)
      · rw [state_oneShot]
    · split_ifs
      · exact good_close ideal o i u
      · exact good_oneShot ideal menu i u m _
      · exact good_oneShot ideal menu i u m o

/-- **Proposition 4, part 1**: in the one-shot variant every participant has the floor at every
    history, for every utility, whatever lotteries are open to the group. -/
theorem prop4_one (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) (m : ℕ) (o : Option (X → ℝ))
    {s : Proc I X} (hs : Sub s (oneShot ideal menu m o)) (i : I) (u : X → ℝ) : HasFloor i u s :=
  (good_oneShot ideal menu i u m o).floor hs

omit [DecidableEq I] [Fintype I] in
/-- The value of the random ballot is the endowment, the average value of the ideals. -/
lemma eu_rb (ideal : I → X → ℝ) (S : Finset I) (u : X → ℝ) :
    eu (rb ideal S) u = avg S fun j => eu (ideal j) u := by
  unfold eu rb avg
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring

/-- **Proposition 4, part 1**: the floor at the root is the endowment. -/
theorem prop4_one_root (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) (m : ℕ) (i : I)
    (u : X → ℝ) : ∃ σ : Strat i (oneShot ideal menu m none),
      ∀ α, avg univ (fun j => eu (ideal j) u) ≤ value i u (oneShot ideal menu m none) σ α := by
  obtain ⟨σ, h⟩ := prop4_one ideal menu m none (Sub.refl _) i u
  refine ⟨σ, fun α => ?_⟩
  have := h α
  rwa [state_oneShot, st, eu_rb] at this

end One

/-! ### Part 2 -/

omit [Fintype X] in
lemma state_run (ideal : I → X → ℝ) (n : ℕ) (S : Finset I) : (run ideal n S).state = rb ideal S := by
  cases n <;> rfl

omit [Fintype X] in
lemma state_seq (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) (D : Finset I → Prop) (m : ℕ)
    (S : Finset I) (o : Option (X → ℝ)) : (seq ideal menu D m S o).state = st ideal S o := by
  cases m with
  | zero =>
    cases o with
    | none => exact state_run ideal _ S
    | some L => rfl
  | succ m =>
    unfold seq
    split_ifs <;> rfl

lemma good_run (ideal : I → X → ℝ) (i : I) (u : X → ℝ) :
    ∀ (n : ℕ) (S : Finset I), n + 1 ≤ S.card → Good i u (run ideal n S)
  | 0, S, _ => good_final i u _
  | n + 1, S, hS => by
    refine good_chance (fun _ => by positivity) (fun a => ?_) fun j => good_run ideal i u n _ ?_
    · simp only [state_run]
      exact rb_fair ideal (by omega) a
    · rw [card_erase_of_mem (mem_in S j)]; omega

/-- With the procedure cut off where i is not present, both conditions hold for i at every history. -/
lemma good_seq (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) {D : Finset I → Prop} {i : I}
    (hD : ∀ S, i ∉ S → D S) (u : X → ℝ) :
    ∀ (m : ℕ) (S : Finset I) (o : Option (X → ℝ)), S.Nonempty → Good i u (seq ideal menu D m S o)
  | 0, S, some L, _ => good_final i u L
  | 0, S, none, hS => good_run ideal i u _ S (by have := hS.card_pos; omega)
  | m + 1, S, o, hS => by
    unfold seq
    by_cases hDS : D S
    · rw [ite_eq_left hDS]; exact good_final i u _
    rw [ite_eq_right hDS]
    have hi : i ∈ S := by
      by_contra h
      exact hDS (hD S h)
    refine good_move ⟨⟨.refuse, fun _ => rfl⟩, fun b hb => ?_⟩ fun b => ?_
    · have hr : (b i).1 = .refuse := by rw [hb]
      by_cases h1 : Called S b
      · simp only [ite_eq_left h1]
        cases o with
        | some L => exact le_rfl
        | none =>
          by_cases h2 : 2 ≤ S.card
          · simp only [ite_eq_left h2]; exact le_rfl
          · simp only [ite_eq_right h2]; exact le_rfl
      · simp only [ite_eq_right h1, dite_eq_right (not_agreed (menu := menu) hi hr), state_seq]
        exact le_rfl
    · by_cases h1 : Called S b
      · simp only [ite_eq_left h1]
        cases o with
        | some L => exact good_final i u L
        | none =>
          by_cases h2 : 2 ≤ S.card
          · simp only [ite_eq_left h2]
            refine good_chance (fun _ => by positivity) (fun a => ?_) fun j =>
              good_seq ideal menu hD u m _ none ?_
            · simp only [state_seq, st]
              exact rb_fair ideal h2 a
            · rw [← card_pos, card_erase_of_mem (mem_in S j)]; omega
          · simp only [ite_eq_right h2]
            exact good_final i u _
      · by_cases h2 : Agreed menu S b
        · simp only [ite_eq_right h1, dite_eq_left h2]
          exact good_seq ideal menu hD u m S _ hS
        · simp only [ite_eq_right h1, dite_eq_right h2]
          exact good_seq ideal menu hD u m S o hS

/-- **Proposition 4, part 2**, for a participant present: until i is removed, i has the floor at every
    history. The procedure is cut off at the sets without i. -/
theorem prop4_two_present (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) (i : I) (m : ℕ)
    {S : Finset I} (hS : S.Nonempty) (o : Option (X → ℝ)) {s : Proc I X}
    (hs : Sub s (seq ideal menu (fun T => i ∉ T) m S o)) (u : X → ℝ) : HasFloor i u s :=
  (good_seq ideal menu (fun _ h => h) u m S o hS).floor hs

omit [Fintype X] [DecidableEq I] in
lemma agreed_choose {menu : Finset I → Set (X → ℝ)} {S : Finset I} (hS : S.Nonempty)
    {b : (i : I) → Act X S i} (h : Agreed menu S b) {L : X → ℝ}
    (hL : ∀ i ∈ S, (b i).1 = .accept L) : h.choose = L := by
  obtain ⟨i, hi⟩ := hS
  have h1 := h.choose_spec.2 i hi
  rw [hL i hi] at h1
  exact (Choice.accept.inj h1).symm

/-- **Proposition 4, part 2**, for one who was removed: where a lottery is open to the group that is worse
    for i than the state, with a step of deliberation left, i does not have the floor. -/
theorem prop4_two_removed (ideal : I → X → ℝ) (menu : Finset I → Set (X → ℝ)) {D : Finset I → Prop}
    {i : I} {S : Finset I} (hS : S.Nonempty) (hD : ¬D S) (hi : i ∉ S) (o : Option (X → ℝ)) (m : ℕ)
    {u : X → ℝ} {L : X → ℝ} (hL : L ∈ menu S) (hlt : eu L u < eu (st ideal S o) u) :
    ¬HasFloor i u (seq ideal menu D (m + 1) S o) := by
  classical
  intro h
  have hs := safe_of_floor i u h
  unfold seq at hs
  rw [ite_eq_right hD] at hs
  obtain ⟨a, ha⟩ := hs
  -- the group accepts L, and i can only refuse
  let b : (k : I) → Act X S k := fun k =>
    if hk : k ∈ S then (⟨.accept L, fun h => absurd hk h⟩ : Act X S k)
    else (⟨.refuse, fun _ => rfl⟩ : Act X S k)
  have hb : ∀ k ∈ S, (b k).1 = .accept L := fun k hk => by
    have : b k = (⟨.accept L, fun h => absurd hk h⟩ : Act X S k) := dite_eq_left hk
    rw [this]
  have hbi : b i = a := by
    have : b i = (⟨.refuse, fun _ => rfl⟩ : Act X S i) := dite_eq_right hi
    rw [this]
    exact Subtype.ext (a.2 hi).symm
  have hcall : ¬Called S b := by
    rintro ⟨k, hk, hc⟩
    rw [hb k hk] at hc
    cases hc
  have hag : Agreed menu S b := ⟨L, hL, hb⟩
  have h1 := ha b hbi
  dsimp only at h1
  rw [ite_eq_right hcall, dite_eq_left hag, state_seq, st, agreed_choose hS hag hb] at h1
  exact absurd hlt (not_lt.2 h1)

end FloorCore
