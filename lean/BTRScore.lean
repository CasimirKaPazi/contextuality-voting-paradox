/-
  Proposition 13 of *Equality of Voters and Alternatives*
  (`notes/equality-of-voters-and-alternatives.md`, Section 7): BTR-score,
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

  Not here: condition 1′ of Proposition 13, which needs the order of equal
  totals drawn by random voters and the tree of clone sets;
  that a ballot and its reverse leave the order of the totals and the
  margins unchanged (they add K to every total and nothing to any margin);
  and the example with seven candidates and the Paley tournament.
-/

module

public import Mathlib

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
lemma split_sorted {f : α → ℤ} {P : α → Prop} [DecidablePred P] {l : List α}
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
        have := hP y (by simp [hy]) x (by simp) hPy hx
        have := hs'.1 y hy
        omega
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

end BTRScore
