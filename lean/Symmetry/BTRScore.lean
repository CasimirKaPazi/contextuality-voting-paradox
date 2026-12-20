/-
  Proposition 13 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 7): BTR-score,
  condition 2′, with the lemma on kings.

  Setting. Candidates form a finite type α. BTR-score puts the candidates in
  the order of their totals and compares the two lowest pairwise; the loser
  is eliminated and the winner meets the next candidate up, and a pairwise
  tie goes to the candidate higher in the order (`btrFrom`, `btr`, for any
  relation "beats" and any order, lowest first).

  * `exists_king`: every group of candidates has a king (`IsKing`): a member
    w such that every member that beats w fails to beat some member, other
    than w, that does not beat w. Take a member that as many members as
    possible do not beat.
  * `pass_group`, `first_group`: in a group whose order is sorted by the
    score r of the ballot of the proof (0, 1 or 2, with 2 for w alone, the
    members with 1 not beating w, and each member with 0 failing to beat a
    member with 1, `GroupOrder`), a champion from below leaves the group
    as itself if it beats every member and as w otherwise, and the lowest
    group passes on w, whatever the order inside the group. The proof
    follows the note: a member other than w that stayed champion to the end
    would have to beat w, or, with score 0, a member with 1 that comes
    after it (`champion_member`).
  * `prop13_order_free`: condition 2′ for K ≥ 2. The profile is given by its
    totals t and its skew-symmetric margins M. The ballot of the proof
    (`ballot`) gives in every group of equal totals 2 to a king (`king`), 1
    to the members that do not beat it and 0 to those that do. In K + 1
    copies of the profile with this ballot, the totals are (K + 1) t + r
    (`tot'`) and the margins (K + 1) M + sign(r u − r v) (`B'`). Then BTR
    elects the same candidate in every order sorted by these totals
    (`Admissible`): the outcome does not depend on how equal totals are
    ordered. By induction over the groups from the bottom, each group
    passes on its king or the champion from below.

  * `prop13_approval`: condition 2′ for K = 1. With approval ballots the
    margin is the difference of the totals (`margA_eq`), so no candidate
    beats one higher in the order and the last candidate wins
    (`btrFrom_last`); one more ballot approving only a candidate with the
    largest total makes it the single highest, and BTR elects it in every
    sorted order.

  * `btr_expand`, `sorted_expand`, `prop13_clones`: condition 1′, for each
    order. "Beats" in p′ comes from "beats" in p, with the clones beating
    and beaten as x is and tied with each other (`CloneBeats`). If the
    clones are consecutive in the place of x (`expand`), BTR along the
    order of p′ elects a clone exactly when it elects x along the order of
    p, and otherwise the same candidate: a champion from below that beats x
    passes all clones, and otherwise the clones take over from each other
    (`step_block`). An order sorted by keys in which the clones share a key
    that no outsider has, such as the totals followed by the scores on the
    drawn ballots, has the clones consecutive (`sorted_expand`).

  * `prop13_score`: condition 1′ on score profiles. With x replaced by
    clones that have its score on every ballot (`ScoreVoting.ext`), the
    clones beat and are beaten as x is and tie with each other
    (`cloneBeats_score`); the keys (`keyS`: the total, then the scores on
    the drawn ballots) of the clones are those of x, and by the exception
    no outsider's key is, once every ballot has been drawn. So for every
    sequence of drawn ballots, and however the remaining ties are broken,
    BTR along the order of p′ elects a clone exactly when it elects x along
    an order of p sorted by the same keys, and otherwise the same
    candidate. The ballots of p′ correspond one to one to those of p, so
    the drawn sequences have the same probabilities.

  * `OrderFree`, `settled`, `settled_lottery`: a ballot and its reverse add K
    to every total and nothing to any margin, so if BTR elects the same
    candidate in every order sorted by the totals, it still does after
    balanced profiles are added. Then the rule elects this candidate with
    probability one, for every distribution over orders sorted by the
    totals, such as that of the drawn sequences of ballots with any way of
    breaking the remaining ties (`tot_le_of_keyS`).
  * `prop13_two_prime`: condition 2′ on score profiles. For every profile
    of ballots from 0 to K ≥ 1 there are k ≥ 1 and a ballot such that k
    copies of the profile with the ballot are settled.

  Not here: the probabilities of the drawn sequences written out, and the
  example with seven candidates and the Paley tournament.
-/

module

public import Mathlib
public import Symmetry.ScoreVoting

@[expose] public section

open Finset

namespace BTRScore

variable {α : Type*}

/-! ### The elimination -/

/-- The champion c meets the next candidate d, which is higher in the order:
    c stays if it beats d, otherwise d takes over (a pairwise tie goes to
    the candidate higher in the order). -/
def btrFrom (B : α → α → Prop) [DecidableRel B] (c : α) (l : List α) : α :=
  l.foldl (fun c d => if B c d then c else d) c

/-- BTR along an order, from the lowest candidate up. -/
def btr (B : α → α → Prop) [DecidableRel B] : List α → Option α
  | [] => none
  | x :: l => some (btrFrom B x l)

lemma btrFrom_append (B : α → α → Prop) [DecidableRel B] (c : α) (l₁ l₂ : List α) :
    btrFrom B c (l₁ ++ l₂) = btrFrom B (btrFrom B c l₁) l₂ := by
  simp [btrFrom, List.foldl_append]

/-- The champion at the end either is c, which beat everyone, or came up at
    some place and beat everyone after it. -/
lemma btrFrom_cases (B : α → α → Prop) [DecidableRel B] (c : α) (l : List α) :
    (btrFrom B c l = c ∧ ∀ y ∈ l, B c y) ∨
      ∃ pre post, l = pre ++ btrFrom B c l :: post ∧ ∀ y ∈ post, B (btrFrom B c l) y := by
  induction l using List.reverseRecOn with
  | nil => left; simp [btrFrom]
  | append_singleton l d ih =>
    have hstep : btrFrom B c (l ++ [d]) =
        if B (btrFrom B c l) d then btrFrom B c l else d := by
      unfold btrFrom; rw [List.foldl_append]; rfl
    by_cases hB : B (btrFrom B c l) d
    · rw [hstep]; simp only [hB, ↓reduceIte]
      rcases ih with ⟨h1, h2⟩ | ⟨pre, post, h1, h2⟩
      · left
        refine ⟨h1, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact h2 y hy
        · simp at hy; subst hy; rwa [h1] at hB
      · right
        refine ⟨pre, post ++ [d], ?_, fun y hy => ?_⟩
        · conv_lhs => rw [h1]
          simp
        rcases List.mem_append.1 hy with hy | hy
        · exact h2 y hy
        · simp at hy; subst hy; exact hB
    · rw [hstep]; simp only [hB, ↓reduceIte]
      right
      exact ⟨l, [], by simp, by simp⟩

lemma btrFrom_of_all (B : α → α → Prop) [DecidableRel B] (c : α) (l : List α)
    (h : ∀ y ∈ l, B c y) : btrFrom B c l = c := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l d ih =>
    rw [btrFrom_append, ih (fun y hy => h y (by simp [hy]))]
    simp [btrFrom, h d (by simp)]

/-! ### Kings -/

/-- w is a king of the group G for the relation "beats": every member that
    beats w fails to beat some member, other than w, that does not beat w. -/
def IsKing (Bp : α → α → Prop) (G : Finset α) (w : α) : Prop :=
  w ∈ G ∧ ∀ g ∈ G, Bp g w → ∃ h ∈ G, h ≠ w ∧ ¬ Bp h w ∧ ¬ Bp g h

/-- **Every group has a king**: a member that as many members as possible
    do not beat, counting itself. -/
theorem exists_king [DecidableEq α] (Bp : α → α → Prop) [DecidableRel Bp]
    (hirr : ∀ a, ¬ Bp a a) (hasym : ∀ a b, Bp a b → ¬ Bp b a) {G : Finset α}
    (hG : G.Nonempty) : ∃ w, IsKing Bp G w := by
  let N : α → Finset α := fun w => G.filter fun h => ¬ Bp h w
  obtain ⟨w, hw, hmax⟩ := G.exists_max_image (fun w => (N w).card) hG
  refine ⟨w, hw, fun g hg hgw => ?_⟩
  by_contra hno
  push Not at hno
  -- g would do better than w
  have hsub : N w ⊂ N g := by
    refine ⟨fun h hh => ?_, fun hsub => ?_⟩
    · obtain ⟨hhG, hhw⟩ := mem_filter.1 hh
      refine mem_filter.2 ⟨hhG, ?_⟩
      by_cases hhw' : h = w
      · subst hhw'; exact hasym _ _ hgw
      · exact hasym _ _ (hno h hhG hhw' hhw)
    · have : g ∈ N w := hsub (mem_filter.2 ⟨hg, hirr g⟩)
      exact (mem_filter.1 this).2 hgw
  have := hmax g hg
  exact absurd (card_lt_card hsub) (not_lt.2 this)

/-! ### Passing a group -/

section Group

variable (B : α → α → Prop) [DecidableRel B]

/-- A group seen from the ballot of the proof: its members in an order
    sorted by their score r on the ballot (0, 1 or 2), w the only member
    with 2, the members with 1 do not beat w, and each member with 0 fails
    to beat some member with 1. -/
structure GroupOrder (r : α → ℕ) (w : α) (g : List α) : Prop where
  nodup : g.Nodup
  sorted : g.Pairwise fun a b => r a ≤ r b
  mem_w : w ∈ g
  two : ∀ x ∈ g, r x = 2 ↔ x = w
  le_two : ∀ x ∈ g, r x ≤ 2
  one : ∀ h ∈ g, r h = 1 → ¬ B h w
  zero : ∀ x ∈ g, r x = 0 → ∃ h ∈ g, r h = 1 ∧ ¬ B x h

variable {B}

/-- In a sorted list, a member with a larger score comes later. -/
lemma later {r : α → ℕ} {g pre post : List α} {z h : α}
    (hs : g.Pairwise fun a b => r a ≤ r b) (hg : g = pre ++ z :: post) (hh : h ∈ g)
    (hlt : r z < r h) : h ∈ post := by
  subst hg
  rcases List.mem_append.1 hh with hh | hh
  · have := (List.pairwise_append.1 hs).2.2 h hh z (by simp)
    omega
  · rcases List.mem_cons.1 hh with rfl | hh
    · omega
    · exact hh

omit [DecidableRel B] in
/-- A member of the group that stays champion to the end is w. -/
lemma champion_member {r : α → ℕ} {w : α} {g pre post : List α} {z : α}
    (hgo : GroupOrder B r w g) (hg : g = pre ++ z :: post) (hpost : ∀ y ∈ post, B z y) :
    z = w := by
  have hz : z ∈ g := by rw [hg]; simp
  by_contra hzw
  have hr : r z < 2 := lt_of_le_of_ne (hgo.le_two z hz) (fun h => hzw ((hgo.two z hz).1 h))
  have hw := later hgo.sorted hg hgo.mem_w (by rw [(hgo.two w hgo.mem_w).2 rfl]; exact hr)
  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h0 | h1
  · have h0 : r z = 0 := by omega
    obtain ⟨h, hh, hh1, hnb⟩ := hgo.zero z hz h0
    exact hnb (hpost h (later hgo.sorted hg hh (by omega)))
  · exact hgo.one z hz h1 (hpost w hw)

/-- **Passing a group.** A champion c from below leaves the group as c if it
    beats every member, and as w otherwise, whatever the order inside the
    group. -/
theorem pass_group {r : α → ℕ} {w : α} {g : List α} (hgo : GroupOrder B r w g) (c : α) : btrFrom B c g = if ∀ y ∈ g, B c y then c else w := by
  split_ifs with hall
  · exact btrFrom_of_all B c g hall
  · rcases btrFrom_cases B c g with ⟨_, h2⟩ | ⟨pre, post, hg, hpost⟩
    · exact absurd h2 hall
    · exact champion_member hgo hg hpost

/-- The lowest group, which starts with its first member, passes on w. -/
theorem first_group {r : α → ℕ} {w : α} {x : α} {g : List α}
    (hgo : GroupOrder B r w (x :: g)) : btrFrom B x g = w := by
  rcases btrFrom_cases B x g with ⟨h1, h2⟩ | ⟨pre, post, hg, hpost⟩
  · rw [h1]
    exact champion_member hgo (pre := []) (post := g) rfl h2
  · have hg' : x :: g = (x :: pre) ++ btrFrom B x g :: post := by
      conv_lhs => rw [hg]
      rfl
    exact champion_member hgo hg' hpost

end Group

/-! ### Proposition 13, condition 2′ -/

section Prop13

/-- In a sorted list, the members with the smaller key come first. -/
lemma split_sorted {β : Type*} [LinearOrder β] {f : α → β} {P : α → Prop} [DecidablePred P]
    {l : List α}
    (hs : l.Pairwise fun a b => f a ≤ f b) (hP : ∀ x ∈ l, ∀ y ∈ l, P x → ¬ P y → f x < f y) :
    l = l.filter (fun a => P a) ++ l.filter (fun a => ¬ P a) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hs' := (List.pairwise_cons.1 hs)
    have ih := ih hs'.2 (fun a ha b hb => hP a (by simp [ha]) b (by simp [hb]))
    by_cases hx : P x
    · simp only [List.filter_cons, hx, decide_true, ↓reduceIte, not_true_eq_false,
        decide_false, Bool.false_eq_true, List.cons_append]
      exact congrArg (x :: ·) ih
    · have hnone : ∀ y ∈ l, ¬ P y := fun y hy hPy => by
        exact absurd (hs'.1 y hy) (not_le.2 (hP y (by simp [hy]) x (by simp) hPy hx))
      have h1 : l.filter (fun a => P a) = [] := List.filter_eq_nil_iff.2 (by simpa using hnone)
      have h2 : l.filter (fun a => ¬ P a) = l := List.filter_eq_self.2 (by simpa using hnone)
      simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte, h1,
        List.nil_append, not_false_eq_true, decide_true]
      exact congrArg (x :: ·) h2.symm

variable [Fintype α] [DecidableEq α] [Nonempty α]

/-- p beats: a positive margin. -/
def Bp (M : α → α → ℤ) (u v : α) : Prop := 0 < M u v

instance (M : α → α → ℤ) : DecidableRel (Bp M) := fun u v => by unfold Bp; infer_instance

/-- The group of candidates with total v. -/
def grp (t : α → ℤ) (v : ℤ) : Finset α := univ.filter fun a => t a = v

/-- A king of each group. -/
noncomputable def king (t : α → ℤ) (M : α → α → ℤ) (hskew : ∀ u v, M u v = -M v u) (v : ℤ) : α :=
  if h : (grp t v).Nonempty then
    Classical.choose (exists_king (Bp M) (fun a => by unfold Bp; have := hskew a a; omega)
      (fun a b h1 => by unfold Bp at *; have := hskew a b; omega) h)
  else Classical.arbitrary α

lemma king_spec {t : α → ℤ} {M : α → α → ℤ} (hskew : ∀ u v, M u v = -M v u) (a : α) :
    IsKing (Bp M) (grp t (t a)) (king t M hskew (t a)) := by
  have h : (grp t (t a)).Nonempty := ⟨a, by simp [grp]⟩
  simp only [king, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_king (Bp M) (fun a => by unfold Bp; have := hskew a a; omega)
      (fun a b h1 => by unfold Bp at *; have := hskew a b; omega) h)

variable (K : ℕ) (t : α → ℤ) (M : α → α → ℤ) (hskew : ∀ u v, M u v = -M v u)

/-- **The ballot of the proof**: in every group 2 to its king, 1 to the
    members that do not beat it, 0 to those that do. -/
noncomputable def ballot (a : α) : ℕ :=
  if a = king t M hskew (t a) then 2 else if 0 < M a (king t M hskew (t a)) then 0 else 1

/-- The totals of K + 1 copies of the profile with the ballot. -/
noncomputable def tot' (a : α) : ℤ := (K + 1) * t a + ballot t M hskew a

/-- Beats, in K + 1 copies of the profile with the ballot. -/
def B' (a b : α) : Prop :=
  0 < (K + 1) * M a b + Int.sign ((ballot t M hskew a : ℤ) - ballot t M hskew b)

noncomputable instance : DecidableRel (B' K t M hskew) := fun a b => by
  unfold B'; infer_instance

/-- An order for BTR: every candidate once, sorted by the totals. -/
def Admissible (l : List α) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l) ∧ l.Pairwise fun a b => tot' K t M hskew a ≤ tot' K t M hskew b

variable {K t M hskew}

lemma ballot_le (a : α) : ballot t M hskew a ≤ 2 := by
  unfold ballot; split_ifs <;> omega

lemma ballot_eq (a : α) :
    (a = king t M hskew (t a) ∧ ballot t M hskew a = 2) ∨
      (a ≠ king t M hskew (t a) ∧ 0 < M a (king t M hskew (t a)) ∧ ballot t M hskew a = 0) ∨
      (a ≠ king t M hskew (t a) ∧ ¬ 0 < M a (king t M hskew (t a)) ∧ ballot t M hskew a = 1) := by
  unfold ballot
  by_cases h1 : a = king t M hskew (t a)
  · left
    exact ⟨h1, by simp only [show (a = king t M hskew (t a)) = True from eq_true h1, ↓reduceIte]⟩
  · by_cases h2 : 0 < M a (king t M hskew (t a))
    · right; left; exact ⟨h1, h2, by simp [h1, h2]⟩
    · right; right; exact ⟨h1, h2, by simp [h1, h2]⟩

/-- The members of a group in a sorted order pass as in the lemma. -/
lemma groupOrder (hK : 2 ≤ K) {v : ℤ} {g : List α} (hnd : g.Nodup)
    (hs : g.Pairwise fun a b => tot' K t M hskew a ≤ tot' K t M hskew b)
    (hmem : ∀ a, a ∈ g ↔ t a = v) {a₀ : α} (ha₀ : t a₀ = v) :
    GroupOrder (B' K t M hskew) (ballot t M hskew) (king t M hskew v) g := by
  have hk := king_spec (t := t) hskew a₀
  rw [ha₀] at hk
  set w := king t M hskew v
  have hwv : t w = v := by have := hk.1; simpa [grp] using this
  -- the ballot on the group
  have hr : ∀ a, t a = v →
      (a = w ∧ ballot t M hskew a = 2) ∨ (a ≠ w ∧ 0 < M a w ∧ ballot t M hskew a = 0) ∨
        (a ≠ w ∧ ¬ 0 < M a w ∧ ballot t M hskew a = 1) := by
    intro a ha
    have := ballot_eq (t := t) (M := M) (hskew := hskew) a
    rw [ha] at this
    exact this
  have hw2 : ballot t M hskew w = 2 := by
    rcases hr w hwv with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd rfl h
    · exact absurd rfl h
  refine ⟨hnd, ?_, (hmem w).2 hwv, ?_, fun x _ => ballot_le x, ?_, ?_⟩
  · refine hs.imp_of_mem fun {a b} ha hb hab => ?_
    have hta := (hmem a).1 ha; have htb := (hmem b).1 hb
    unfold tot' at hab
    rw [hta, htb] at hab
    omega
  · intro x hx
    rcases hr x ((hmem x).1 hx) with ⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
    · exact ⟨fun _ => h1, fun _ => h2⟩
    · exact ⟨fun e => by omega, fun e => absurd e h1⟩
    · exact ⟨fun e => by omega, fun e => absurd e h1⟩
  · intro h hh h1
    rcases hr h ((hmem h).1 hh) with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨hhw, hnb, _⟩
    · omega
    · omega
    unfold B'
    rw [h1, hw2]
    have : (K + 1 : ℤ) * M h w ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hnb)
    norm_num
    omega
  · intro x hx h0
    obtain ⟨hxw, hb⟩ : x ≠ w ∧ 0 < M x w := by
      rcases hr x ((hmem x).1 hx) with ⟨_, h2⟩ | ⟨h1, h3, _⟩ | ⟨_, _, h2⟩
      · omega
      · exact ⟨h1, h3⟩
      · omega
    obtain ⟨h, hhG, hhw, hnb, hnxh⟩ := hk.2 x (by simp [grp, (hmem x).1 hx]) hb
    have hth : t h = v := by simpa [grp] using hhG
    have hh1 : ballot t M hskew h = 1 := by
      rcases hr h hth with ⟨e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, e⟩
      · exact absurd e hhw
      · exact absurd e hnb
      · exact e
    refine ⟨h, (hmem h).2 hth, hh1, ?_⟩
    unfold B'
    rw [h0, hh1]
    have : (K + 1 : ℤ) * M x h ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hnxh)
    norm_num
    omega

/-- **Proposition 13, condition 2′.** Add the ballot of the proof to K + 1
    copies of the profile, K ≥ 2. Then BTR elects the same candidate in every
    order of the candidates sorted by their totals: the outcome does not
    depend on how equal totals are ordered. -/
theorem prop13_order_free (hK : 2 ≤ K) {l₁ l₂ : List α} (h₁ : Admissible K t M hskew l₁)
    (h₂ : Admissible K t M hskew l₂) : btr (B' K t M hskew) l₁ = btr (B' K t M hskew) l₂ := by
  -- by induction over the remaining candidates, a union of whole groups
  suffices H : ∀ n (S : Finset α), S.card = n → (∀ a ∈ S, ∀ b, t b = t a → b ∈ S) →
      ∀ l₁ l₂ : List α, l₁.Nodup → l₂.Nodup → (∀ a, a ∈ l₁ ↔ a ∈ S) → (∀ a, a ∈ l₂ ↔ a ∈ S) →
      l₁.Pairwise (fun a b => tot' K t M hskew a ≤ tot' K t M hskew b) →
      l₂.Pairwise (fun a b => tot' K t M hskew a ≤ tot' K t M hskew b) →
      (∀ c, btrFrom (B' K t M hskew) c l₁ = btrFrom (B' K t M hskew) c l₂) ∧
        btr (B' K t M hskew) l₁ = btr (B' K t M hskew) l₂ by
    exact (H _ univ rfl (fun _ _ _ _ => mem_univ _) l₁ l₂ h₁.1 h₂.1 (fun a => by simp [h₁.2.1 a])
      (fun a => by simp [h₂.2.1 a]) h₁.2.2 h₂.2.2).2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hcard hS l₁ l₂ hn₁ hn₂ hm₁ hm₂ hs₁ hs₂
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have e₁ : l₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (hm₁ a).1 ha
    have e₂ : l₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (hm₂ a).1 ha
    subst e₁ e₂
    exact ⟨fun _ => rfl, rfl⟩
  -- the lowest group
  obtain ⟨a₀, ha₀S, hmin⟩ := S.exists_min_image t hne
  set v := t a₀
  let P : α → Prop := fun a => t a = v
  have hlt : ∀ x ∈ S, ∀ y ∈ S, P x → ¬ P y → tot' K t M hskew x < tot' K t M hskew y := by
    intro x hx y hy hPx hPy
    have hty : v < t y := lt_of_le_of_ne (hmin y hy) (fun e => hPy e.symm)
    unfold tot'
    have := ballot_le (t := t) (M := M) (hskew := hskew) x
    have : (K + 1 : ℤ) * t x + 3 ≤ (K + 1) * t y := by
      rw [hPx]; have : (K : ℤ) + 1 ≥ 3 := by exact_mod_cast (by omega : K + 1 ≥ 3)
      nlinarith
    omega
  have hsplit : ∀ l : List α, (∀ a, a ∈ l ↔ a ∈ S) →
      l.Pairwise (fun a b => tot' K t M hskew a ≤ tot' K t M hskew b) →
      l = l.filter (fun a => P a) ++ l.filter (fun a => ¬ P a) := fun l hm hs =>
    split_sorted hs fun x hx y hy => hlt x ((hm x).1 hx) y ((hm y).1 hy)
  have hgo : ∀ l : List α, l.Nodup → (∀ a, a ∈ l ↔ a ∈ S) →
      l.Pairwise (fun a b => tot' K t M hskew a ≤ tot' K t M hskew b) →
      GroupOrder (B' K t M hskew) (ballot t M hskew) (king t M hskew v)
        (l.filter fun a => P a) := fun l hn hm hs =>
    groupOrder hK (hn.filter _) (hs.filter _) (fun a => by
      simp only [List.mem_filter, decide_eq_true_eq, hm, P]
      exact ⟨fun h => h.2, fun h => ⟨hS a₀ ha₀S a h, h⟩⟩) rfl
  -- the rest is a union of whole groups, with fewer candidates
  set S' := S.filter fun a => ¬ P a
  have hS'card : S'.card < n := by
    rw [← hcard]
    exact card_lt_card (filter_ssubset.2 ⟨a₀, ha₀S, by simp [P, v]⟩)
  have hS' : ∀ a ∈ S', ∀ b, t b = t a → b ∈ S' := by
    intro a ha b hb
    obtain ⟨haS, haP⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨hS a haS b hb, by simp only [P] at haP ⊢; rw [hb]; exact haP⟩
  have hrest : ∀ l : List α, l.Nodup → (∀ a, a ∈ l ↔ a ∈ S) →
      (l.filter fun a => ¬ P a).Nodup ∧ (∀ a, a ∈ l.filter (fun a => ¬ P a) ↔ a ∈ S') :=
    fun l hn hm => ⟨hn.filter _, fun a => by simp [S', hm]⟩
  obtain ⟨hr₁n, hr₁m⟩ := hrest l₁ hn₁ hm₁
  obtain ⟨hr₂n, hr₂m⟩ := hrest l₂ hn₂ hm₂
  have IH := ih _ hS'card S' rfl hS' _ _ hr₁n hr₂n hr₁m hr₂m (hs₁.filter _) (hs₂.filter _)
  have hgmem : ∀ l : List α, (∀ a, a ∈ l ↔ a ∈ S) → ∀ y, y ∈ l.filter (fun a => P a) ↔ P y := by
    intro l hm y
    simp only [List.mem_filter, decide_eq_true_eq, hm]
    exact ⟨fun h => h.2, fun h => ⟨hS a₀ ha₀S y h, h⟩⟩
  have hpass : ∀ c, btrFrom (B' K t M hskew) c l₁ = btrFrom (B' K t M hskew) c l₂ := by
    intro c
    rw [hsplit l₁ hm₁ hs₁, hsplit l₂ hm₂ hs₂, btrFrom_append, btrFrom_append,
      pass_group (hgo l₁ hn₁ hm₁ hs₁), pass_group (hgo l₂ hn₂ hm₂ hs₂)]
    have : (∀ y ∈ l₁.filter (fun a => P a), B' K t M hskew c y) ↔
        (∀ y ∈ l₂.filter (fun a => P a), B' K t M hskew c y) := by
      simp only [hgmem l₁ hm₁, hgmem l₂ hm₂]
    split_ifs with h1 h2 h2
    · exact IH.1 c
    · exact absurd (this.1 h1) h2
    · exact absurd (this.2 h2) h1
    · exact IH.1 _
  refine ⟨hpass, ?_⟩
  -- with no champion from below, the lowest group passes on its king
  have hfirst : ∀ l : List α, l.Nodup → (∀ a, a ∈ l ↔ a ∈ S) →
      l.Pairwise (fun a b => tot' K t M hskew a ≤ tot' K t M hskew b) →
      btr (B' K t M hskew) l =
        some (btrFrom (B' K t M hskew) (king t M hskew v) (l.filter fun a => ¬ P a)) := by
    intro l hn hm hs
    have hsp := hsplit l hm hs
    have hgo' := hgo l hn hm hs
    obtain ⟨x, g, hxg⟩ : ∃ x g, l.filter (fun a => P a) = x :: g := by
      cases h : l.filter (fun a => P a) with
      | nil =>
        have := (hgmem l hm a₀).2 rfl
        rw [h] at this; simp at this
      | cons x g => exact ⟨x, g, rfl⟩
    have heq : btr (B' K t M hskew) l =
        btr (B' K t M hskew) (l.filter (fun a => P a) ++ l.filter (fun a => ¬ P a)) :=
      congrArg _ hsp
    rw [heq, hxg]
    simp only [List.cons_append, btr]
    rw [btrFrom_append]
    rw [hxg] at hgo'
    rw [first_group hgo']
  rw [hfirst l₁ hn₁ hm₁ hs₁, hfirst l₂ hn₂ hm₂ hs₂, IH.1]

end Prop13

/-! ### Proposition 13 for approval ballots (K = 1) -/

section Approval

/-- The total of a candidate. -/
def totA (p : Multiset (α → ℕ)) (c : α) : ℤ := (p.map fun b => (b c : ℤ)).sum

/-- The margin of u over v: the voters who score u higher, minus those who
    score v higher. -/
def margA (p : Multiset (α → ℕ)) (u v : α) : ℤ :=
  (p.map fun b => Int.sign ((b u : ℤ) - b v)).sum

/-- With approval ballots the margin is the difference of the totals. -/
lemma margA_eq {p : Multiset (α → ℕ)} (hp : ∀ b ∈ p, ∀ c, b c ≤ 1) (u v : α) :
    margA p u v = totA p u - totA p v := by
  induction p using Multiset.induction_on with
  | empty => simp [margA, totA]
  | cons b p ih =>
    have hb := hp b (Multiset.mem_cons_self b p)
    have ih := ih (fun c hc => hp c (Multiset.mem_cons_of_mem hc))
    simp only [margA, totA, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih]
    have hu := hb u; have hv := hb v
    have : Int.sign ((b u : ℤ) - b v) = (b u : ℤ) - b v := by
      interval_cases (b u) <;> interval_cases (b v) <;> rfl
    rw [this]; ring

/-- If no candidate beats one higher in the order, the last candidate wins. -/
lemma btrFrom_last (B : α → α → Prop) [DecidableRel B] {f : α → ℤ}
    (hB : ∀ c d, f c ≤ f d → ¬ B c d) :
    ∀ (l : List α) (c : α), (∀ d ∈ l, f c ≤ f d) → l.Pairwise (fun a b => f a ≤ f b) →
      (hl : l ≠ []) → btrFrom B c l = l.getLast hl := by
  intro l
  induction l with
  | nil => intro c _ _ h; exact absurd rfl h
  | cons d l ih =>
    intro c hc hs _
    have hstep : btrFrom B c (d :: l) = btrFrom B d l := by
      simp [btrFrom, hB c d (hc d (by simp))]
    rw [hstep]
    by_cases hne : l = []
    · subst hne; rfl
    · rw [ih d (List.pairwise_cons.1 hs).1 (List.pairwise_cons.1 hs).2 hne, List.getLast_cons hne]

variable [DecidableEq α]

/-- The ballot that approves w alone. -/
def approveOnly (w : α) : α → ℕ := fun c => if c = w then 1 else 0

/-- **Proposition 13 for K = 1.** With approval ballots, add one ballot for a
    candidate w with the largest total. Then BTR elects w in every order
    sorted by the totals, so the outcome does not depend on how equal totals
    are ordered: k = 1 suffices. -/
theorem prop13_approval {p : Multiset (α → ℕ)} (hp : ∀ b ∈ p, ∀ c, b c ≤ 1) {w : α}
    (hw : ∀ c, totA p c ≤ totA p w) {l : List α} (hall : ∀ a, a ∈ l)
    (hs : l.Pairwise fun a b => totA (p + {approveOnly w}) a ≤ totA (p + {approveOnly w}) b) :
    btr (fun c d => 0 < margA (p + {approveOnly w}) c d) l = some w := by
  set q := p + {approveOnly w}
  have hq : ∀ b ∈ q, ∀ c, b c ≤ 1 := by
    intro b hb c
    rcases Multiset.mem_add.1 hb with hb | hb
    · exact hp b hb c
    · simp only [Multiset.mem_singleton] at hb
      rw [hb]; unfold approveOnly; split_ifs <;> simp
  have htq : ∀ c, totA q c = totA p c + if c = w then 1 else 0 := by
    intro c; simp [q, totA, approveOnly]
  have hB : ∀ c d, totA q c ≤ totA q d → ¬ 0 < margA q c d := by
    intro c d h; rw [margA_eq hq]; omega
  -- the last candidate of the order is w, the only one with the largest total
  cases l with
  | nil => exact absurd (hall w) (by simp)
  | cons x l =>
    show some (btrFrom _ x l) = some w
    congr 1
    by_cases hne : l = []
    · subst hne; have := hall w; simp at this; exact this.symm
    rw [btrFrom_last _ hB l x (List.pairwise_cons.1 hs).1 (List.pairwise_cons.1 hs).2 hne]
    -- every candidate is at most the last
    have hlast : ∀ a, totA q a ≤ totA q (l.getLast hne) := by
      intro a
      have hla : l.getLast hne ∈ x :: l := by simp [List.getLast_mem]
      rcases List.mem_cons.1 (hall a) with rfl | ha
      · exact (List.pairwise_cons.1 hs).1 _ (List.getLast_mem hne)
      · -- a is in l, before or at the last
        have hl' := (List.pairwise_cons.1 hs).2
        obtain ⟨pre, post, hpp⟩ := List.append_of_mem ha
        by_cases hpost : post = []
        · subst hpost
          have : l.getLast hne = a := by simp [hpp]
          rw [this]
        · have hmem : l.getLast hne ∈ post := by
            have : l.getLast hne = post.getLast hpost := by
              simp only [hpp, List.getLast_append_of_ne_nil _ (List.cons_ne_nil a post)]
              rw [List.getLast_cons hpost]
            rw [this]; exact List.getLast_mem hpost
          rw [hpp] at hl'
          exact List.rel_of_pairwise_cons (List.pairwise_append.1 hl').2.1 hmem
    by_contra hne'
    have h1 := hlast w
    rw [htq, htq] at h1
    simp only [↓reduceIte, hne'] at h1
    have h2 := hw (l.getLast hne)
    omega

end Approval

/-! ### Condition 1′: clones pass as x did -/

section Clones

variable {O X : Type*}

/-- A candidate of p′ read as one of p: an outsider as itself, a clone as
    x (`none`). -/
def φ : O ⊕ X → Option O
  | .inl u => some u
  | .inr _ => none

/-- "Beats" in p′ from "beats" in p: the clones beat and are beaten as x is,
    and tie with each other. -/
structure CloneBeats (B : Option O → Option O → Prop) (B' : O ⊕ X → O ⊕ X → Prop) : Prop where
  out_out : ∀ u v, B' (.inl u) (.inl v) ↔ B (some u) (some v)
  out_cl : ∀ u k, B' (.inl u) (.inr k) ↔ B (some u) none
  cl_out : ∀ k u, B' (.inr k) (.inl u) ↔ B none (some u)
  cl_cl : ∀ k l, ¬ B' (.inr k) (.inr l)

/-- The block of a candidate of p in an order of p′: an outsider alone, x
    replaced by the clones in the order cl. -/
def block (cl : List X) : Option O → List (O ⊕ X)
  | none => cl.map .inr
  | some u => [.inl u]

/-- An order of p with x replaced by the clones, consecutive, in the order
    cl. -/
def expand (cl : List X) (l : List (Option O)) : List (O ⊕ X) := l.flatMap (block cl)

variable {B : Option O → Option O → Prop} [DecidableRel B]
  {B' : O ⊕ X → O ⊕ X → Prop} [DecidableRel B']

omit [DecidableRel B] in
/-- From a clone, a run of clones ends with a clone. -/
lemma clone_run (hc : CloneBeats B B') (cl : List X) (k : X) :
    ∃ k', btrFrom B' (.inr k) (cl.map .inr) = .inr k' := by
  induction cl generalizing k with
  | nil => exact ⟨k, rfl⟩
  | cons j t ih =>
    obtain ⟨k', hk'⟩ := ih j
    refine ⟨k', ?_⟩
    simp only [btrFrom, List.map_cons, List.foldl_cons, hc.cl_cl k j, ↓reduceIte] at hk' ⊢
    exact hk'

/-- One block of p′ acts as the candidate of p it stands for. -/
lemma step_block (hc : CloneBeats B B') {cl : List X} (hcl : cl ≠ []) (c : O ⊕ X)
    (a : Option O) :
    φ (btrFrom B' c (block cl a)) = if B (φ c) a then φ c else a := by
  cases a with
  | some u =>
    cases c with
    | inl v =>
      by_cases h : B (some v) (some u) <;> simp [block, btrFrom, hc.out_out, φ, h]
    | inr k =>
      by_cases h : B none (some u) <;> simp [block, btrFrom, hc.cl_out, φ, h]
  | none =>
    obtain ⟨j, t, rfl⟩ := List.exists_cons_of_ne_nil hcl
    cases c with
    | inl v =>
      by_cases hB : B (some v) none
      · rw [btrFrom_of_all B' _ _ fun y hy => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
          exact (hc.out_cl v k).2 hB]
        simp [φ, hB]
      · have : btrFrom B' (.inl v) (block (j :: t) none) = btrFrom B' (.inr j) (t.map .inr) := by
          simp [block, btrFrom, (hc.out_cl v j), hB]
        obtain ⟨k', hk'⟩ := clone_run hc t j
        rw [this, hk']
        simp [φ, hB]
    | inr k =>
      have : btrFrom B' (.inr k) (block (j :: t) none) =
          btrFrom B' (.inr k) ((j :: t).map .inr) := rfl
      obtain ⟨k', hk'⟩ := clone_run hc (j :: t) k
      rw [this, hk']
      exact (ite_self none).symm

/-- Along an order with the clones consecutive, the champion of p′ stands
    for the champion of p. -/
lemma btrFrom_expand (hc : CloneBeats B B') {cl : List X} (hcl : cl ≠ []) (c : O ⊕ X)
    (l : List (Option O)) :
    φ (btrFrom B' c (expand cl l)) = btrFrom B (φ c) l := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    have he : expand cl (a :: l) = block cl a ++ expand cl l := List.flatMap_cons
    rw [he, btrFrom_append, ih, step_block hc hcl]
    rfl

/-- **Condition 1′ of Proposition 13, for one order.** In an order of p′ in
    which the clones are consecutive in the place of x, BTR elects a clone
    exactly when it elects x in the order of p, and otherwise the same
    candidate. -/
theorem btr_expand (hc : CloneBeats B B') {cl : List X} (hcl : cl ≠ []) (l : List (Option O)) :
    (btr B' (expand cl l)).map φ = btr B l := by
  cases l with
  | nil => rfl
  | cons a l =>
    have he : expand cl (a :: l) = block cl a ++ expand cl l := List.flatMap_cons
    rw [he]
    cases a with
    | some u =>
      simp only [block, List.singleton_append, btr, Option.map_some]
      rw [btrFrom_expand hc hcl]
      rfl
    | none =>
      obtain ⟨j, t, rfl⟩ := List.exists_cons_of_ne_nil hcl
      simp only [block, List.map_cons, List.cons_append, btr, Option.map_some]
      rw [btrFrom_append, btrFrom_expand hc hcl]
      obtain ⟨k', hk'⟩ := clone_run hc t j
      rw [hk']
      rfl

omit [DecidableRel B] [DecidableRel B'] in
lemma eq_map_inl {A : List (O ⊕ X)} (h : ∀ a ∈ A, ∃ u, a = .inl u) :
    A = (A.filterMap Sum.getLeft?).map .inl := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨u, rfl⟩ := h a (by simp)
    simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
    exact congrArg _ (ih fun b hb => h b (by simp [hb]))

omit [DecidableRel B] [DecidableRel B'] in
lemma eq_map_inr {A : List (O ⊕ X)} (h : ∀ a ∈ A, ∃ k, a = .inr k) :
    A = (A.filterMap Sum.getRight?).map .inr := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨k, rfl⟩ := h a (by simp)
    simp only [List.filterMap_cons, Sum.getRight?_inr, List.map_cons]
    exact congrArg _ (ih fun b hb => h b (by simp [hb]))

omit [DecidableRel B] [DecidableRel B'] in
lemma expand_map_some (cl : List X) (L : List O) :
    expand cl (L.map some) = L.map .inl := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    simp only [List.map_cons, expand, List.flatMap_cons, block, List.singleton_append] at ih ⊢
    exact congrArg _ ih

omit [DecidableRel B] [DecidableRel B'] in
/-- **The clones are consecutive.** An order of p′ sorted by keys in which
    the clones share one key that no outsider has is an order of p, sorted
    by the same keys with x in the place of the clones, with x replaced by
    the clones in some order. -/
theorem sorted_expand [Nonempty X] {K : Type*} [LinearOrder K] (κ : O ⊕ X → K) {c : K}
    (hcl : ∀ k, κ (.inr k) = c) (hout : ∀ u, κ (.inl u) ≠ c) {l' : List (O ⊕ X)}
    (hnd : l'.Nodup) (hall : ∀ a, a ∈ l') (hs : l'.Pairwise fun a b => κ a ≤ κ b) :
    ∃ l cl, l' = expand cl l ∧ cl ≠ [] ∧ l.Nodup ∧ (∀ a, a ∈ l) ∧
      l.Pairwise fun a b => Option.elim a c (fun u => κ (.inl u)) ≤
        Option.elim b c (fun u => κ (.inl u)) := by
  classical
  set A := l'.filter fun a => κ a < c
  set R := l'.filter fun a => ¬ κ a < c
  have h1 : l' = A ++ R := split_sorted (P := fun a => κ a < c) hs fun x _ y _ hx hy =>
    lt_of_lt_of_le hx (not_lt.1 hy)
  have hR : R.Pairwise fun a b => κ a ≤ κ b := hs.filter _
  set C := R.filter fun a => κ a = c
  set D := R.filter fun a => ¬ κ a = c
  have h2 : R = C ++ D := split_sorted (P := fun a => κ a = c) hR fun x hx y hy hxc hyc => by
    have : ¬ κ y < c := by simpa using (List.mem_filter.1 hy).2
    exact lt_of_le_of_ne (hxc ▸ not_lt.1 this) (Ne.symm (hxc ▸ hyc))
  have hA : ∀ a ∈ A, κ a < c := fun a ha => by simpa using (List.mem_filter.1 ha).2
  have hC : ∀ a ∈ C, κ a = c := fun a ha => by simpa using (List.mem_filter.1 ha).2
  have hD : ∀ a ∈ D, c < κ a := fun a ha => by
    have h1 := (List.mem_filter.1 ha).2
    have h2 := (List.mem_filter.1 (List.mem_filter.1 ha).1).2
    simp only [decide_eq_true_eq] at h1 h2
    exact lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)
  have hAl : ∀ a ∈ A, ∃ u, a = .inl u := fun a ha => by
    cases a with
    | inl u => exact ⟨u, rfl⟩
    | inr k => exact absurd (hA _ ha) (by rw [hcl]; exact lt_irrefl c)
  have hDl : ∀ a ∈ D, ∃ u, a = .inl u := fun a ha => by
    cases a with
    | inl u => exact ⟨u, rfl⟩
    | inr k => exact absurd (hD _ ha) (by rw [hcl]; exact lt_irrefl c)
  have hCr : ∀ a ∈ C, ∃ k, a = .inr k := fun a ha => by
    cases a with
    | inl u => exact absurd (hC _ ha) (hout u)
    | inr k => exact ⟨k, rfl⟩
  set A₀ := A.filterMap Sum.getLeft?
  set D₀ := D.filterMap Sum.getLeft?
  set cl := C.filterMap Sum.getRight?
  have eA : A = A₀.map .inl := eq_map_inl hAl
  have eD : D = D₀.map .inl := eq_map_inl hDl
  have eC : C = cl.map .inr := eq_map_inr hCr
  have hl' : l' = A₀.map .inl ++ cl.map .inr ++ D₀.map .inl := by
    rw [h1, h2, ← eA, ← eC, ← eD, List.append_assoc]
  refine ⟨A₀.map some ++ none :: D₀.map some, cl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl']
    simp only [expand, List.flatMap_append, List.flatMap_cons, block]
    rw [← expand, ← expand, expand_map_some, expand_map_some, List.append_assoc]
  · intro h
    obtain ⟨k⟩ := ‹Nonempty X›
    have hk := hall (.inr k)
    rw [hl', h] at hk
    simp at hk
  · rw [List.nodup_middle, List.nodup_cons]
    refine ⟨by simp, ?_⟩
    rw [← List.map_append]
    refine List.Nodup.map (fun _ _ h => Option.some_injective _ h) ?_
    have : List.Sublist ((A₀ ++ D₀).map (Sum.inl : O → O ⊕ X)) l' := by
      rw [hl', List.map_append]
      exact (List.sublist_append_left _ _).append (List.Sublist.refl _)
    exact (this.nodup hnd).of_map _
  · intro a
    cases a with
    | none => simp
    | some u =>
      have hu := hall (.inl u)
      rw [hl'] at hu
      simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
        or_false, Sum.inl.injEq, exists_eq_right] at hu
      simp only [List.mem_append, List.mem_map, Option.some.injEq, exists_eq_right,
        List.mem_cons, reduceCtorEq, false_or]
      exact hu
  · have hA₀ : ∀ u ∈ A₀, κ (.inl u) < c := fun u hu => hA _ (eA ▸ List.mem_map_of_mem hu)
    have hD₀ : ∀ u ∈ D₀, c < κ (.inl u) := fun u hu => hD _ (eD ▸ List.mem_map_of_mem hu)
    have pA : A₀.Pairwise fun u v => κ (.inl u) ≤ κ (.inl v) := by
      have : A.Pairwise fun a b => κ a ≤ κ b := by
        have := hs; rw [h1] at this; exact (List.pairwise_append.1 this).1
      rw [eA] at this
      exact (List.pairwise_map (R := fun a b : O ⊕ X => κ a ≤ κ b)).1 this
    have pD : D₀.Pairwise fun u v => κ (.inl u) ≤ κ (.inl v) := by
      have : D.Pairwise fun a b => κ a ≤ κ b := by
        have := hR; rw [h2] at this; exact (List.pairwise_append.1 this).2.1
      rw [eD] at this
      exact (List.pairwise_map (R := fun a b : O ⊕ X => κ a ≤ κ b)).1 this
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨List.pairwise_map.2 pA, ⟨?_, List.pairwise_map.2 pD⟩, ?_⟩
    · intro b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
      exact (hD₀ u hu).le
    · intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (hA₀ u hu).le
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
        exact ((hA₀ u hu).trans (hD₀ v hv)).le

/-- **Condition 1′ of Proposition 13.** Let the order of p′ be sorted by
    keys in which the clones share one key that no outsider has: the totals
    and the scores on the ballots drawn, on which clones agree with each
    other and with x, while by the exception of condition 1′ no outsider
    agrees with them on every ballot. Then the clones are consecutive in an
    order of p sorted by the same keys, and BTR along the order of p′ elects
    a clone exactly when it elects x along that order of p, and otherwise
    the same candidate. -/
theorem prop13_clones [Nonempty X] (hc : CloneBeats B B') {K : Type*} [LinearOrder K]
    (κ : O ⊕ X → K) {c : K} (hcl : ∀ k, κ (.inr k) = c) (hout : ∀ u, κ (.inl u) ≠ c)
    {l' : List (O ⊕ X)} (hnd : l'.Nodup) (hall : ∀ a, a ∈ l')
    (hs : l'.Pairwise fun a b => κ a ≤ κ b) :
    ∃ l : List (Option O), l.Nodup ∧ (∀ a, a ∈ l) ∧
      (l.Pairwise fun a b => Option.elim a c (fun u => κ (.inl u)) ≤
        Option.elim b c (fun u => κ (.inl u))) ∧
      (btr B' l').map φ = btr B l := by
  obtain ⟨l, cl, rfl, hcl', hnd', hall', hs'⟩ := sorted_expand κ hcl hout hnd hall hs
  exact ⟨l, hnd', hall', hs', btr_expand hc hcl' l⟩

end Clones

/-! ### Condition 1′ on score profiles -/

section Score

open ScoreVoting (Ballot ext tot tot_ext)

variable {O X : Type*}

/-- The margin of u over v in a profile of score ballots. -/
def margS {α : Type*} (p : Multiset (Ballot α)) (u v : α) : ℤ :=
  (p.map fun b => Int.sign ((b u : ℤ) - b v)).sum

/-- u beats v: a positive margin. -/
def BS {α : Type*} (p : Multiset (Ballot α)) (u v : α) : Prop := 0 < margS p u v

instance {α : Type*} (p : Multiset (Ballot α)) : DecidableRel (BS p) := fun u v => by
  unfold BS; infer_instance

/-- The key of a candidate: its total, then its scores on the drawn ballots
    in turn, compared in lexicographic order. -/
def keyS {α : Type*} (p : Multiset (Ballot α)) (σ : List (Ballot α)) (c : α) : List ℕ :=
  tot p c :: σ.map fun b => b c

lemma margS_ext (p : Multiset (Ballot (Option O))) (u v : O ⊕ X) :
    margS (p.map ext) u v = margS p (Schulze.proj u) (Schulze.proj v) := by
  simp only [margS, Multiset.map_map]
  rfl

/-- With x replaced by clones that have its score on every ballot, the
    clones beat and are beaten as x is, and tie with each other. -/
theorem cloneBeats_score (p : Multiset (Ballot (Option O))) :
    CloneBeats (BS p) (BS (p.map (ext (X := X)))) where
  out_out u v := by simp only [BS, margS_ext]; rfl
  out_cl u k := by simp only [BS, margS_ext]; rfl
  cl_out k u := by simp only [BS, margS_ext]; rfl
  cl_cl k l := by
    rw [BS, margS_ext]
    simp [Schulze.proj, margS]

lemma keyS_ext (p : Multiset (Ballot (Option O))) (σ : List (Ballot (Option O))) (c : O ⊕ X) :
    keyS (p.map ext) (σ.map ext) c = keyS p σ (Schulze.proj c) := by
  simp [keyS, tot_ext, Function.comp_def, ScoreVoting.ext]

/-- **Condition 1′ of Proposition 13 on score profiles.** Let p′ arise from
    p by replacing x with clones that have its score on every ballot, and
    let no outsider have the score of x on every ballot (the exception).
    Let the drawn ballots σ include every ballot of p, and let the order of
    p′ be sorted by the totals and then the scores on the drawn ballots,
    with any remaining ties broken in any way. Then there is an order of p,
    sorted by the same keys, along which BTR elects x exactly when BTR along
    the order of p′ elects a clone, and otherwise the same candidate. -/
theorem prop13_score [Nonempty X] (p : Multiset (Ballot (Option O)))
    (σ : List (Ballot (Option O))) (hσ : ∀ b ∈ p, b ∈ σ)
    (hexc : ∀ u, ∃ b ∈ p, b (some u) ≠ b none) {l' : List (O ⊕ X)} (hnd : l'.Nodup)
    (hall : ∀ a, a ∈ l')
    (hs : l'.Pairwise fun a b => keyS (p.map ext) (σ.map ext) a ≤ keyS (p.map ext) (σ.map ext) b) :
    ∃ l : List (Option O), l.Nodup ∧ (∀ a, a ∈ l) ∧
      (l.Pairwise fun a b => keyS p σ a ≤ keyS p σ b) ∧
      (btr (BS (p.map ext)) l').map φ = btr (BS p) l := by
  have hcl : ∀ k : X, keyS (p.map ext) (σ.map ext) (.inr k) = keyS p σ none := fun k => by
    rw [keyS_ext]; rfl
  have hout : ∀ u : O, keyS (p.map ext) (σ.map ext) (.inl u : O ⊕ X) ≠ keyS p σ none := by
    intro u h
    rw [keyS_ext] at h
    obtain ⟨b, hb, hne⟩ := hexc u
    simp only [keyS, List.cons.injEq] at h
    exact hne (List.map_inj_left.1 h.2 b (hσ b hb))
  obtain ⟨l, hnd', hall', hs', hw⟩ :=
    prop13_clones (cloneBeats_score p) _ hcl hout hnd hall hs
  refine ⟨l, hnd', hall', hs'.imp fun {a b} h => ?_, hw⟩
  have e : ∀ a : Option O, Option.elim a (keyS p σ none)
      (fun u => keyS (p.map ext) (σ.map (ext (X := X))) (.inl u)) = keyS p σ a := by
    intro a; cases a with
    | none => rfl
    | some u => rw [Option.elim_some, keyS_ext]; rfl
  rwa [e, e] at h

end Score

/-! ### Settled profiles and condition 2′ on score profiles -/

section Settled

open ScoreVoting (Ballot tot tot_add Balanced)

variable {α : Type*}

lemma btr_congr {B C : α → α → Prop} [DecidableRel B] [DecidableRel C]
    (h : ∀ u v, B u v ↔ C u v) (l : List α) : btr B l = btr C l := by
  have e : B = C := funext fun u => funext fun v => propext (h u v)
  subst e
  congr!

lemma margS_add (p q : Multiset (Ballot α)) (u v : α) :
    margS (p + q) u v = margS p u v + margS q u v := by
  simp [margS]

/-- A balanced profile adds nothing to any margin. -/
lemma margS_balanced {K : ℕ} {Q : Multiset (Ballot α)} (hQ : Balanced K Q) (u v : α) :
    margS Q u v = 0 := by
  obtain ⟨bs, hbs, rfl⟩ := hQ
  induction bs with
  | nil => simp [margS]
  | cons b bs ih =>
    have hb := hbs b (by simp)
    have ih := ih fun e he => hbs e (by simp [he])
    rw [List.map_cons, List.sum_cons, margS_add, ih, add_zero]
    have e : ((K - b u : ℕ) : ℤ) - ((K - b v : ℕ) : ℤ) = -((b u : ℤ) - b v) := by
      have := hb u; have := hb v; omega
    simp only [margS, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, ScoreVoting.rev, e, Int.sign_neg]
    ring

/-- BTR elects a in every order sorted by the totals. -/
def OrderFree (p : Multiset (Ballot α)) (a : α) : Prop :=
  ∀ l : List α, l.Nodup → (∀ c, c ∈ l) → (l.Pairwise fun c d => tot p c ≤ tot p d) →
    btr (BS p) l = some a

/-- **Proposition 13, settled.** A balanced profile changes nothing. -/
theorem settled {K : ℕ} {p Q : Multiset (Ballot α)} {a : α} (h : OrderFree p a)
    (hQ : Balanced K Q) : OrderFree (p + Q) a := by
  intro l hn hall hs
  obtain ⟨m, hm⟩ := ScoreVoting.balanced hQ
  rw [btr_congr (C := BS p) fun u v => by rw [BS, margS_add, margS_balanced hQ, add_zero]; rfl]
  exact h l hn hall (hs.imp fun {c d} h => by rw [tot_add, tot_add, hm, hm] at h; omega)

/-- The key of the drawn ballots puts the totals first. -/
lemma tot_le_of_keyS {p : Multiset (Ballot α)} {σ : List (Ballot α)} {c d : α}
    (h : keyS p σ c ≤ keyS p σ d) : tot p c ≤ tot p d := by
  by_contra hlt
  exact absurd h (not_le.2 (List.cons_lt_cons_iff.2 (Or.inl (not_le.1 hlt))))

/-- The lottery of the rule, when the order is drawn with the weights μ: the probability that BTR
    elects c. -/
noncomputable def lottery [DecidableEq α] {Ω : Type*} [Fintype Ω] (p : Multiset (Ballot α)) (μ : Ω → ℝ)
    (o : Ω → List α) (c : α) : ℝ := ∑ ω, if btr (BS p) (o ω) = some c then μ ω else 0

/-- Then the rule elects a with probability one, before and after a balanced profile is added,
    for every distribution over orders sorted by the totals. -/
theorem settled_lottery [DecidableEq α] {K : ℕ} {p Q : Multiset (Ballot α)} {a : α}
    (h : OrderFree p a) (hQ : Balanced K Q) {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (h1 : ∑ ω, μ ω = 1)
    {o : Ω → List α} (ho : ∀ ω, μ ω ≠ 0 → (o ω).Nodup ∧ (∀ c, c ∈ o ω) ∧
      (o ω).Pairwise fun c d => tot (p + Q) c ≤ tot (p + Q) d) :
    lottery (p + Q) μ o = Pi.single a 1 := by
  have key : ∀ c ω, (if btr (BS (p + Q)) (o ω) = some c then μ ω else 0) =
      if a = c then μ ω else 0 := by
    intro c ω
    by_cases hμ : μ ω = 0
    · simp [hμ]
    · obtain ⟨n, al, s⟩ := ho ω hμ
      rw [settled h hQ _ n al s]
      simp
  funext c
  simp only [lottery, key]
  by_cases hc : a = c
  · subst hc; simp [h1]
  · simp [hc, Ne.symm hc]

/-- **Proposition 13, condition 2′**, on score profiles with ballots from 0 to K. -/
theorem prop13_two_prime [Fintype α] [DecidableEq α] [Nonempty α] {K : ℕ} (hK : 1 ≤ K)
    (p : Multiset (Ballot α)) (hp : ∀ b ∈ p, ∀ c, b c ≤ K) :
    ∃ (k : ℕ) (r : Ballot α) (a : α), 1 ≤ k ∧ (∀ c, r c ≤ K) ∧ OrderFree (k • p + {r}) a ∧
      ∀ Q, Balanced K Q → OrderFree (k • p + {r} + Q) a := by
  suffices H : ∃ (k : ℕ) (r : Ballot α) (a : α), 1 ≤ k ∧ (∀ c, r c ≤ K) ∧
      OrderFree (k • p + {r}) a by
    obtain ⟨k, r, a, h1, h2, h3⟩ := H
    exact ⟨k, r, a, h1, h2, h3, fun Q hQ => settled h3 hQ⟩
  rcases hK.eq_or_lt with rfl | hK
  · obtain ⟨w, -, hw⟩ := exists_max_image univ (totA p) univ_nonempty
    have e : ∀ q : Multiset (Ballot α), ∀ c, totA q c = (tot q c : ℤ) := fun q c => by
      simp [totA, tot, Multiset.map_map]
    refine ⟨1, approveOnly w, w, le_rfl, fun c => by unfold approveOnly; split_ifs <;> simp, ?_⟩
    intro l _ hall hs
    rw [one_smul] at hs ⊢
    exact prop13_approval hp (fun c => hw c (mem_univ c)) hall
      (hs.imp fun {c d} h => by rw [e, e]; exact_mod_cast h)
  · have hskew : ∀ u v, margS p u v = -margS p v u := fun u v => by
      unfold margS
      rw [← Multiset.sum_map_neg]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => ?_)
      rw [← Int.sign_neg]; congr 1; ring
    let t : α → ℤ := fun c => tot p c
    set q := (K + 1) • p + {ballot t (margS p) hskew} with hq
    have ht : ∀ c, tot' K t (margS p) hskew c = (tot q c : ℤ) := fun c => by
      simp [hq, tot', tot, t, Multiset.map_nsmul, Multiset.sum_nsmul]
    have hB : ∀ u v, B' K t (margS p) hskew u v ↔ BS q u v := fun u v => by
      unfold B' BS
      rw [hq, margS_add]
      simp [margS, Multiset.map_nsmul, Multiset.sum_nsmul]
    have hadm : ∀ l : List α, l.Nodup → (∀ c, c ∈ l) →
        (l.Pairwise fun c d => tot q c ≤ tot q d) → Admissible K t (margS p) hskew l :=
      fun l hn hall hs => ⟨hn, hall, hs.imp fun {c d} h => by rw [ht, ht]; exact_mod_cast h⟩
    let l₀ := (univ : Finset α).toList.mergeSort fun c d => decide (tot q c ≤ tot q d)
    have hperm : l₀.Perm univ.toList := List.mergeSort_perm _ _
    have h₀ : l₀.Nodup ∧ (∀ c, c ∈ l₀) ∧ l₀.Pairwise fun c d => tot q c ≤ tot q d := by
      refine ⟨hperm.nodup_iff.2 (nodup_toList _), fun c => hperm.mem_iff.2 (by simp), ?_⟩
      have := List.pairwise_mergeSort (le := fun c d : α => decide (tot q c ≤ tot q d))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) univ.toList
      exact this.imp fun {a b} h => by simpa using h
    obtain ⟨a, ha⟩ : ∃ a, btr (BS q) l₀ = some a := by
      cases hl : l₀ with
      | nil => have := h₀.2.1 (Classical.arbitrary α); rw [hl] at this; simp at this
      | cons x l => exact ⟨_, rfl⟩
    refine ⟨K + 1, ballot t (margS p) hskew, a, by omega,
      fun c => (ballot_le c).trans hK, fun l hn hall hs => ?_⟩
    rw [← ha, ← btr_congr hB, ← btr_congr hB]
    exact prop13_order_free hK (hadm l hn hall hs) (hadm l₀ h₀.1 h₀.2.1 h₀.2.2)

end Settled

end BTRScore
