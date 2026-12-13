/-
  Proposition 12 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 7): score voting,
  approval voting included, with ties broken by random voters in turn,
  satisfies EC-VA.

  Setting. Candidates form a finite type α. A score ballot gives every
  candidate a natural number (`α → ℕ`), at most K for a range 0 to K; a
  profile is a multiset of ballots, so the rule is anonymous by
  construction. The total of a candidate is the sum of its scores, and the
  winners are the candidates with the largest total (`winners`).

  The tie-breaker (`R`, `rule`): voters are drawn independently until every
  ballot of the profile has come up. What matters is the order in which the
  different ballots first come up: the next new ballot is b with probability
  the share of b among the ballots not yet seen. Each new ballot narrows the
  remaining candidates to those it scores highest among them (`narrow`), and
  when every ballot has come up the remaining candidates share the
  probability equally (`unif`). `R` follows this recursion over the set of
  ballots not yet seen, with the number of voters holding each ballot as its
  weight.

  * `R_sum`, `rule_sum`: the rule gives a lottery.
  * Condition 1′ (`prop12_clones`): the candidates of p are `Option O`, with
    x = `none`, and those of p′ are `O ⊕ X`, with x replaced by a nonempty
    finite set X of clones, which get the score of x on every ballot
    (`ext`, with the merge `Schulze.proj`). If no outsider has the score of x on every ballot of p (the
    exception: else a member of X would be indistinguishable from it), then
    every outsider keeps its probability and X gets in total that of x.
    Every narrowing treats X as it treats x (`narrow_pre`), and when every
    ballot has come up the remaining candidates have the same score on every
    ballot, so x does not remain together with an outsider.
  * Condition 2′: a ballot and its reverse (K minus every score) add K to
    every total (`balanced`), so a profile with a single winner is settled
    (`settled_of_single`); at a tie, one more ballot that gives K to one of
    the winners and 0 to everyone else leaves a single winner
    (`single_after_ballot`), so the profile with it is settled
    (`prop12_tie`). One ballot suffices, k = 1.

  * `prop18a`: Proposition 18 (a): with the drawn ballots counted again at
    weights below any vote, every total becomes a list (the total, then the
    score on each drawn ballot), and the candidates with the
    lexicographically largest lists (`lexTop`) are the winners narrowed by
    each drawn ballot in turn, as in the tie-breaker above (`lexTop_eq`).

  Not here: neutrality and the dependence on shares only, which are clear
  from the definition.
-/

module

public import Mathlib
public import Symmetry.Schulze

@[expose] public section

namespace ScoreVoting

open Finset
open Schulze (proj)

/-! ### The rule -/

section Rule

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A score ballot. -/
abbrev Ballot (α : Type*) := α → ℕ

/-- The total of a candidate. -/
def tot (p : Multiset (Ballot α)) (c : α) : ℕ := (p.map (· c)).sum

/-- The candidates with the largest total. -/
def winners (p : Multiset (Ballot α)) : Finset α :=
  univ.filter fun c => ∀ d, tot p d ≤ tot p c

/-- The candidates of T that the ballot b scores highest among them. -/
noncomputable def narrow (b : Ballot α) (T : Finset α) : Finset α :=
  T.filter fun c => ∀ d ∈ T, b d ≤ b c

/-- The uniform lottery on T. -/
noncomputable def unif (T : Finset α) (c : α) : ℝ := if c ∈ T then 1 / (T.card : ℝ) else 0

/-- The tie-breaker: D the ballots not yet seen, T the remaining candidates,
    n the number of steps left. -/
noncomputable def R (p : Multiset (Ballot α)) : ℕ → Finset (Ballot α) → Finset α → α → ℝ
  | 0, _, T => unif T
  | n + 1, D, T => if D = ∅ then unif T else
      fun c => ∑ b ∈ D, ((p.count b : ℝ) / ∑ e ∈ D, (p.count e : ℝ)) * R p n (D.erase b) (narrow b T) c

/-- **Score voting with ties broken by random voters in turn.** -/
noncomputable def rule (p : Multiset (Ballot α)) : α → ℝ :=
  R p p.toFinset.card p.toFinset (winners p)

lemma narrow_subset (b : Ballot α) (T : Finset α) : narrow b T ⊆ T := filter_subset _ _

lemma narrow_nonempty (b : Ballot α) {T : Finset α} (hT : T.Nonempty) : (narrow b T).Nonempty := by
  obtain ⟨c, hc, hmax⟩ := T.exists_max_image b hT
  exact ⟨c, mem_filter.2 ⟨hc, hmax⟩⟩

omit [DecidableEq α] in
lemma winners_nonempty [Nonempty α] (p : Multiset (Ballot α)) : (winners p).Nonempty := by
  obtain ⟨c, -, hc⟩ := (univ : Finset α).exists_max_image (tot p) univ_nonempty
  exact ⟨c, mem_filter.2 ⟨mem_univ _, fun d => hc d (mem_univ _)⟩⟩

lemma unif_sum {T : Finset α} (hT : T.Nonempty) : ∑ c, unif T c = 1 := by
  unfold unif
  rw [← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  field_simp

omit [DecidableEq α] in
/-- The weights of the next ballot add up to one. -/
lemma weights_sum {p : Multiset (Ballot α)} {D : Finset (Ballot α)} (hD : D ⊆ p.toFinset)
    (hne : D.Nonempty) : ∑ b ∈ D, (p.count b : ℝ) / ∑ e ∈ D, (p.count e : ℝ) = 1 := by
  rw [← sum_div]
  apply div_self
  apply ne_of_gt
  obtain ⟨b, hb⟩ := hne
  refine lt_of_lt_of_le ?_ (single_le_sum (fun e _ => Nat.cast_nonneg _) hb)
  exact_mod_cast Multiset.count_pos.2 (Multiset.mem_toFinset.1 (hD hb))

/-- The tie-breaker gives a lottery. -/
theorem R_sum (p : Multiset (Ballot α)) :
    ∀ n D T, D ⊆ p.toFinset → T.Nonempty → ∑ c, R p n D T c = 1 := by
  intro n
  induction n with
  | zero => intro D T _ hT; exact unif_sum hT
  | succ n ih =>
    intro D T hD hT
    simp only [R]
    split_ifs with h
    · exact unif_sum hT
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [← weights_sum hD (nonempty_iff_ne_empty.2 h)]
    refine sum_congr rfl fun b hb => ?_
    rw [ih _ _ ((erase_subset _ _).trans hD) (narrow_nonempty b hT), mul_one]

theorem rule_sum [Nonempty α] (p : Multiset (Ballot α)) : ∑ c, rule p c = 1 :=
  R_sum p _ _ _ subset_rfl (winners_nonempty p)

/-- With a single remaining candidate the tie-breaker elects it. -/
lemma R_single (p : Multiset (Ballot α)) (w : α) :
    ∀ n D, D ⊆ p.toFinset → R p n D {w} = unif {w} := by
  intro n
  induction n with
  | zero => intro D _; rfl
  | succ n ih =>
    intro D hD
    simp only [R]
    split_ifs with h
    · rfl
    funext c
    have hn : ∀ b, narrow b ({w} : Finset α) = {w} := by
      intro b; ext d; simp +contextual [narrow]
    simp_rw [hn,
      ih _ ((erase_subset _ _).trans hD), ← sum_mul]
    rw [weights_sum hD (nonempty_iff_ne_empty.2 h), one_mul]

end Rule

/-! ### Condition 1′: clones -/

section Clones

variable {O X : Type*}

lemma proj_surj [Nonempty X] : Function.Surjective (proj : O ⊕ X → Option O) := by
  intro a
  cases a with
  | none => exact ⟨.inr (Classical.arbitrary X), rfl⟩
  | some u => exact ⟨.inl u, rfl⟩

/-- The ballot with x replaced by the clones, each with the score of x. -/
def ext (b : Ballot (Option O)) : Ballot (O ⊕ X) := fun c => b (proj c)

lemma ext_injective [Nonempty X] : Function.Injective (ext : Ballot (Option O) → Ballot (O ⊕ X)) := by
  intro b b' h
  funext a
  obtain ⟨c, rfl⟩ := proj_surj (X := X) a
  exact congrFun h c

lemma tot_ext (p : Multiset (Ballot (Option O))) (c : O ⊕ X) :
    tot (p.map ext) c = tot p (proj c) := by
  simp [tot, Multiset.map_map, Function.comp_def, ext]

variable [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X]

/-- The candidates of p′ whose merge lies in T. -/
noncomputable def pre (T : Finset (Option O)) : Finset (O ⊕ X) := univ.filter fun c => proj c ∈ T

omit [DecidableEq X] in
@[simp] lemma mem_pre {T : Finset (Option O)} {c : O ⊕ X} : c ∈ pre T ↔ proj c ∈ T := by
  simp [pre]

omit [DecidableEq X] in
lemma winners_ext [Nonempty X] (p : Multiset (Ballot (Option O))) :
    winners (p.map (ext (X := X))) = pre (winners p) := by
  ext c
  simp only [winners, pre, mem_filter, mem_univ, true_and, tot_ext]
  constructor
  · intro h a
    obtain ⟨d, rfl⟩ := proj_surj (X := X) a
    exact h d
  · intro h d; exact h _

lemma narrow_pre [Nonempty X] (b : Ballot (Option O)) (T : Finset (Option O)) :
    narrow (ext b) (pre (X := X) T) = pre (narrow b T) := by
  ext c
  simp only [narrow, pre, mem_filter, mem_univ, true_and, ext]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun a ha => ?_⟩
    obtain ⟨d, rfl⟩ := proj_surj (X := X) a
    exact h d ha
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun d hd => h _ hd⟩

omit [DecidableEq O] [DecidableEq X] in
lemma count_ext [Nonempty X] (p : Multiset (Ballot (Option O))) (b : Ballot (Option O)) :
    (p.map (ext (X := X))).count (ext b) = p.count b :=
  Multiset.count_map_eq_count' _ _ ext_injective _

omit [DecidableEq O] [DecidableEq X] in
lemma toFinset_ext (p : Multiset (Ballot (Option O))) :
    (p.map (ext (X := X))).toFinset = p.toFinset.image ext := by
  ext b; simp

lemma card_pre_of_some {T : Finset (Option O)} (hT : none ∉ T) :
    (pre (X := X) T).card = T.card := by
  have : pre (X := X) T = (T.attach.image fun a => Sum.inl (Option.get a.1 (by
      rcases a with ⟨a, ha⟩; cases a with
      | none => exact absurd ha hT
      | some _ => rfl))) := by
    ext c
    simp only [pre, mem_filter, mem_univ, true_and, mem_image, mem_attach]
    constructor
    · intro hc
      cases c with
      | inl u => exact ⟨⟨some u, hc⟩, rfl⟩
      | inr k => exact absurd hc hT
    · rintro ⟨⟨a, ha⟩, -, rfl⟩
      cases a with
      | none => exact absurd ha hT
      | some u => simpa [proj] using ha
  rw [this, card_image_of_injective, card_attach]
  intro a b h
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  cases a with
  | none => exact absurd ha hT
  | some u =>
    cases b with
    | none => exact absurd hb hT
    | some v => simp only [Option.get_some, Sum.inl.injEq] at h; subst h; rfl

lemma pre_none : pre (X := X) ({none} : Finset (Option O)) = univ.image Sum.inr := by
  ext c; cases c <;> simp [pre, proj]

/-- **The clones at the end.** If the remaining candidates have the same
    score on every ballot, and x has not the scores of an outsider on every
    ballot, the uniform lotteries correspond. -/
lemma unif_clones [Nonempty X] {p : Multiset (Ballot (Option O))}
    (hexc : ∀ u : O, ∃ b ∈ p, b (some u) ≠ b none) {T : Finset (Option O)}
    (hT : ∀ b ∈ p, ∀ c ∈ T, ∀ d ∈ T, b c = b d) :
    (∀ u : O, unif (pre (X := X) T) (.inl u) = unif T (some u)) ∧
      ∑ k : X, unif (pre (X := X) T) (.inr k) = unif T none := by
  by_cases hx : none ∈ T
  · -- then x is alone
    have hTx : T = {none} := by
      ext a
      simp only [mem_singleton]
      constructor
      · intro ha
        cases a with
        | none => rfl
        | some u =>
          obtain ⟨b, hb, hne⟩ := hexc u
          exact absurd (hT b hb _ ha _ hx) hne
      · rintro rfl; exact hx
    subst hTx
    rw [pre_none]
    refine ⟨fun u => by simp [unif], ?_⟩
    simp only [unif, mem_image, mem_univ, true_and, exists_apply_eq_apply, ↓reduceIte,
      Sum.inr.injEq, sum_const, card_univ, nsmul_eq_mul, mem_singleton,
      card_singleton, Nat.cast_one]
    rw [card_image_of_injective _ Sum.inr_injective, card_univ]
    have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · refine ⟨fun u => ?_, ?_⟩
    · rw [unif, unif, card_pre_of_some hx]
      simp only [mem_pre, proj]
    · simp only [unif, mem_pre, proj, hx, ↓reduceIte, sum_const_zero]

/-- The tie-breaker after cloning, by induction over the ballots not yet
    seen. -/
theorem R_clones [Nonempty X] (p : Multiset (Ballot (Option O)))
    (hexc : ∀ u : O, ∃ b ∈ p, b (some u) ≠ b none) :
    ∀ n D T, D ⊆ p.toFinset → D.card = n →
      (∀ b ∈ p, b ∉ D → ∀ c ∈ T, ∀ d ∈ T, b c = b d) →
      (∀ u : O, R (p.map ext) n (D.image ext) (pre (X := X) T) (.inl u) = R p n D T (some u)) ∧
      ∑ k : X, R (p.map ext) n (D.image ext) (pre (X := X) T) (.inr k) = R p n D T none := by
  intro n
  induction n with
  | zero =>
    intro D T _ hcard hT
    have hD : D = ∅ := card_eq_zero.1 hcard
    subst hD
    exact unif_clones hexc (fun b hb => hT b hb (Finset.notMem_empty b))
  | succ n ih =>
    intro D T hD hcard hT
    have hne : D ≠ ∅ := by rintro rfl; simp at hcard
    have hne' : D.image (ext (X := X)) ≠ ∅ := by simpa using hne
    simp only [R, hne, hne', ↓reduceIte]
    have hsum : ∑ e ∈ D.image (ext (X := X)), ((p.map ext).count e : ℝ) =
        ∑ e ∈ D, (p.count e : ℝ) := by
      rw [sum_image (fun a _ b _ h => ext_injective h)]
      simp only [count_ext]
    have hstep : ∀ b ∈ D, ((D.image (ext (X := X))).erase (ext b)) = (D.erase b).image ext := by
      intro b _
      rw [image_erase ext_injective]
    have ih' : ∀ b ∈ D,
        (∀ u : O, R (p.map ext) n ((D.erase b).image ext) (pre (X := X) (narrow b T)) (.inl u) =
          R p n (D.erase b) (narrow b T) (some u)) ∧
        ∑ k : X, R (p.map ext) n ((D.erase b).image ext) (pre (X := X) (narrow b T)) (.inr k) =
          R p n (D.erase b) (narrow b T) none := fun b hb => ih (D.erase b) (narrow b T)
      ((erase_subset _ _).trans hD) (by rw [card_erase_of_mem hb, hcard]; rfl)
      (by
        intro e he heD c hc d hd
        by_cases heb : e = b
        · subst heb
          have h1 := (mem_filter.1 hc).2 d (narrow_subset _ _ hd)
          have h2 := (mem_filter.1 hd).2 c (narrow_subset _ _ hc)
          omega
        · exact hT e he (fun h => heD (mem_erase.2 ⟨heb, h⟩)) c (narrow_subset _ _ hc) d
            (narrow_subset _ _ hd))
    rw [hsum]
    refine ⟨fun u => ?_, ?_⟩
    · rw [sum_image (fun a _ b _ h => ext_injective h)]
      refine sum_congr rfl fun b hb => ?_
      rw [count_ext, hstep b hb, narrow_pre, (ih' b hb).1 u]
    · rw [sum_comm, sum_image (fun a _ b _ h => ext_injective h)]
      refine sum_congr rfl fun b hb => ?_
      rw [← mul_sum, count_ext, hstep b hb, narrow_pre, (ih' b hb).2]

/-- **Proposition 12, condition 1′.** When x is replaced by a nonempty set
    of clones, outside the exception, every outsider keeps its probability
    and the clones together get that of x. -/
theorem prop12_clones [Nonempty X] (p : Multiset (Ballot (Option O)))
    (hexc : ∀ u : O, ∃ b ∈ p, b (some u) ≠ b none) :
    (∀ u : O, rule (p.map (ext (X := X))) (.inl u) = rule p (some u)) ∧
      ∑ k : X, rule (p.map (ext (X := X))) (.inr k) = rule p none := by
  unfold rule
  have hcard : (p.map (ext (X := X))).toFinset.card = p.toFinset.card := by
    rw [toFinset_ext, card_image_of_injective _ ext_injective]
  rw [hcard, toFinset_ext, winners_ext]
  exact R_clones p hexc _ _ _ subset_rfl rfl
    (fun b hb hbD => absurd (Multiset.mem_toFinset.2 hb) hbD)

end Clones

/-! ### Condition 2′ -/

section Ties

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The reverse of a ballot with range 0 to K. -/
def rev (K : ℕ) (b : Ballot α) : Ballot α := fun c => K - b c

/-- A balanced profile: ballots in the range 0 to K, each with its reverse. -/
def Balanced (K : ℕ) (Q : Multiset (Ballot α)) : Prop :=
  ∃ bs : List (Ballot α), (∀ b ∈ bs, ∀ c, b c ≤ K) ∧ Q = (bs.map fun b => ({b, rev K b} : Multiset _)).sum

omit [Fintype α] [DecidableEq α] in
/-- A balanced profile adds the same to every total. -/
lemma balanced {K : ℕ} {Q : Multiset (Ballot α)} (hQ : Balanced K Q) :
    ∃ m, ∀ c, tot Q c = m := by
  obtain ⟨bs, hbs, rfl⟩ := hQ
  refine ⟨K * bs.length, fun c => ?_⟩
  induction bs with
  | nil => simp [tot]
  | cons b bs ih =>
    have hb := hbs b (by simp)
    have := ih (fun e he => hbs e (by simp [he]))
    simp only [tot, List.map_cons, List.sum_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, rev, List.length_cons] at this ⊢
    rw [this, Nat.add_sub_cancel' (hb c)]
    ring

omit [Fintype α] [DecidableEq α] in
lemma tot_add (p q : Multiset (Ballot α)) (c : α) : tot (p + q) c = tot p c + tot q c := by
  simp [tot]

/-- For the complete rule, a profile is settled if no balanced profile
    changes its lottery. -/
def Settled (K : ℕ) (p : Multiset (Ballot α)) : Prop :=
  ∀ Q, Balanced K Q → rule (p + Q) = rule p

/-- **A profile with a single winner is settled.** -/
theorem settled_of_single {K : ℕ} {p : Multiset (Ballot α)} {w : α} (hw : winners p = {w}) :
    Settled K p := by
  intro Q hQ
  obtain ⟨m, hm⟩ := balanced hQ
  have hw' : winners (p + Q) = {w} := by
    rw [← hw]
    ext c
    simp only [winners, mem_filter, mem_univ, true_and, tot_add, hm, add_le_add_iff_right]
  unfold rule
  rw [hw, hw', R_single _ _ _ _ subset_rfl, R_single _ _ _ _ subset_rfl]

/-- The ballot that gives K to w and 0 to everyone else. -/
def push (K : ℕ) (w : α) : Ballot α := fun c => if c = w then K else 0

/-- At a tie, one more ballot for one of the winners leaves it the single
    winner. -/
theorem single_after_ballot {K : ℕ} (hK : 0 < K) {p : Multiset (Ballot α)} {w : α}
    (hw : w ∈ winners p) : winners (p + {push K w}) = {w} := by
  have hmax := (mem_filter.1 hw).2
  ext c
  simp only [winners, mem_filter, mem_univ, true_and, mem_singleton, tot_add]
  have ht : ∀ d, tot {push K w} d = if d = w then K else 0 := by
    intro d; simp [tot, push]
  constructor
  · intro h
    by_contra hcw
    have := h w
    rw [ht, ht] at this
    simp only [↓reduceIte, hcw] at this
    have := hmax c
    omega
  · rintro rfl d
    rw [ht, ht]
    simp only [↓reduceIte]
    have := hmax d
    split_ifs <;> omega

/-- **Proposition 12, condition 2′.** Every profile becomes settled with one
    more ballot: k = 1. -/
theorem prop12_tie [Nonempty α] {K : ℕ} (hK : 0 < K) (p : Multiset (Ballot α)) :
    ∃ r : Ballot α, (∀ c, r c ≤ K) ∧ Settled K (p + {r}) := by
  obtain ⟨w, hw⟩ := winners_nonempty p
  refine ⟨push K w, fun c => by unfold push; split_ifs <;> omega,
    settled_of_single (single_after_ballot hK hw)⟩

end Ties

/-! ### Proposition 18 (a): the voters vote again -/

section VoteAgain

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A candidate's list of sums: its score on each ballot of the list, in
    turn. -/
def keyL (bs : List (Ballot α)) (c : α) : List ℕ := bs.map fun b => b c

/-- The members of T whose lists are lexicographically largest. -/
def lexTop (bs : List (Ballot α)) (T : Finset α) : Finset α :=
  T.filter fun c => ∀ d ∈ T, ¬ keyL bs c < keyL bs d

/-- The largest lists are found by narrowing with each ballot in turn. -/
theorem lexTop_eq (bs : List (Ballot α)) (T : Finset α) :
    lexTop bs T = bs.foldl (fun T b => narrow b T) T := by
  induction bs generalizing T with
  | nil => ext c; simp [lexTop, keyL]
  | cons b bs ih =>
    rw [List.foldl_cons, ← ih]
    ext c
    simp only [lexTop, narrow, keyL, mem_filter, List.map_cons, List.cons_lt_cons_iff, not_or,
      not_and]
    constructor
    · rintro ⟨hc, h⟩
      have hmax : ∀ d ∈ T, b d ≤ b c := fun d hd => not_lt.1 (h d hd).1
      refine ⟨⟨hc, hmax⟩, fun d ⟨hd, hdmax⟩ => (h d hd).2 (le_antisymm (hdmax c hc) (hmax d hd))⟩
    · rintro ⟨⟨hc, hmax⟩, h⟩
      refine ⟨hc, fun d hd => ⟨not_lt.2 (hmax d hd), fun heq => h d ⟨hd, fun e he => ?_⟩⟩⟩
      rw [← heq]; exact hmax e he

/-- **Proposition 18 (a).** Counting the drawn ballots once more at weights
    below any vote, the candidates with the lexicographically largest list
    (the total, then the score on each drawn ballot in turn) are those that
    the tie-breaker of Section 7 keeps: the winners, narrowed by each drawn
    ballot in turn. -/
theorem prop18a (p : Multiset (Ballot α)) (bs : List (Ballot α)) :
    lexTop (tot p :: bs) univ = bs.foldl (fun T b => narrow b T) (winners p) := by
  rw [lexTop_eq, List.foldl_cons]
  congr 1
  ext c
  simp [narrow, winners]

end VoteAgain

end ScoreVoting
