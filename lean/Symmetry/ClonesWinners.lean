/-
  Proposition 10 and the remark on sets of winners of *Equality of Voters
  and Alternatives* (`notes/symmetry/equality-of-voters-and-alternatives.md`,
  Sections 6 and 4).

  Proposition 10. Setting: candidates are `Fin n`, and a ballot gives every
  candidate a value in a type β, a score or the level of a ranking with
  equal ranks (`b : Fin n → β`); two candidates are ranked equal when they
  have the same value. A profile is a multiset of ballots, so rules are
  anonymous by construction, and a family of rules gives a number to every
  candidate at every profile, for every number of candidates.
  * `NeutralW`: renaming the candidates by σ renames the lottery.
  * `IndepClonesW`: independence of clones in the wider sense, for a pair of
    clones: at a profile on `n + 1` candidates in which every ballot ranks
    the new candidate `Fin.last n` equal to x, every other candidate keeps
    the probability it has in the profile without the new candidate, and
    the two clones together get the probability of x.
  * `prop10`: if the rules for n and n + 1 candidates are neutral and the
    family is independent of clones in this sense, then at every profile
    in which every ballot ranks a and x equal, a and x get probability zero.
    The proof is the note's: exchanging a and x fixes the profile, so they
    get the same q; copy x into the new candidate (`extend`), which every
    ballot ranks equal to x and a, so a, x and the new candidate get the same
    q′, and independence of clones gives q′ = q and 2q′ = q.
  Asking neutrality and independence of clones only for these two sizes and
  for a pair of clones makes the statement stronger. Since the ballots are
  any functions into β, the statement covers score and approval ballots and
  rankings with equal ranks given by levels; for ballots of any kind the
  note replaces "ranked equal on every ballot" by "indistinguishable", which
  is not stated here.

  The remark on sets of winners (Section 4), for strict rankings in the
  encoding of `EqualityVA.lean` (ballots as lists, a pair of clones x and
  `Fin.last m` adjacent on every ballot). A rule W gives every profile a set
  of winners; it is independent of clones as a set (`WinnersIndep`) if,
  after x is replaced by the two clones, every other candidate is a winner
  exactly when it was one before, and some clone is a winner exactly when x
  was.
  * `fav`: a voter's favourite among the winners, the first winner on the
    ballot.
  * `fav_unclone`: a voter's favourite in the profile without the clones is
    the merge of the voter's favourite with them.
  * `remark_winners`: breaking ties by a random voter's favourite among the
    winners (`favRule`, each voter with weight one over the size of the
    profile) gives a family of rules that is independent of clones
    (`EqualityVA.IndepClones`).
-/

module

public import Mathlib
public import Symmetry.EqualityVA

@[expose] public section

namespace ClonesWinners

open EqualityVA

/-! ### Proposition 10 -/

section Prop10

variable {β : Type*}

/-- A family of rules on ballots with values in β, one for each number of
    candidates. -/
abbrev RuleW (β : Type*) := ∀ n, Multiset (Fin n → β) → Fin n → ℝ

/-- Neutrality for `n` candidates: renaming the candidates renames the
    lottery. -/
def NeutralW (L : RuleW β) (n : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) p x, L n (p.map (fun b => b ∘ σ.symm)) (σ x) = L n p x

/-- The ballot without the new candidate `Fin.last n`. -/
def unc {n : ℕ} (b : Fin (n + 1) → β) : Fin n → β := b ∘ Fin.castSucc

/-- Independence of clones in the wider sense, for the pair x and
    `Fin.last n`, ranked equal on every ballot. -/
def IndepClonesW (L : RuleW β) : Prop :=
  ∀ n (x : Fin n) (p : Multiset (Fin (n + 1) → β)),
    (∀ b ∈ p, b (Fin.last n) = b (Fin.castSucc x)) →
    (∀ y, y ≠ x → L (n + 1) p (Fin.castSucc y) = L n (p.map unc) y) ∧
    L (n + 1) p (Fin.castSucc x) + L (n + 1) p (Fin.last n) = L n (p.map unc) x

/-- A ballot that ranks u and v equal is fixed by exchanging them. -/
lemma comp_swap {n : ℕ} {b : Fin n → β} {u v : Fin n} (h : b u = b v) :
    b ∘ (Equiv.swap u v).symm = b := by
  funext y
  simp only [Function.comp_apply, Equiv.symm_swap]
  rcases eq_or_ne y u with rfl | hu
  · simp [h]
  rcases eq_or_ne y v with rfl | hv
  · simp [h]
  · rw [Equiv.swap_apply_of_ne_of_ne hu hv]

/-- If every ballot ranks u and v equal, a neutral rule gives them the same
    probability. -/
lemma eq_of_equal {L : RuleW β} {n : ℕ} (hn : NeutralW L n) {p : Multiset (Fin n → β)}
    {u v : Fin n} (h : ∀ b ∈ p, b u = b v) : L n p v = L n p u := by
  have hp : p.map (fun b => b ∘ (Equiv.swap u v).symm) = p := by
    conv_rhs => rw [← Multiset.map_id p]
    exact Multiset.map_congr rfl fun b hb => comp_swap (h b hb)
  have := hn (Equiv.swap u v) p u
  rwa [hp, Equiv.swap_apply_left] at this

/-- The ballot with a new candidate `Fin.last n` ranked equal to x. -/
def extend {n : ℕ} (x : Fin n) (b : Fin n → β) : Fin (n + 1) → β :=
  Fin.snoc (α := fun _ => β) b (b x)

@[simp] lemma extend_castSucc {n : ℕ} (x : Fin n) (b : Fin n → β) (y : Fin n) :
    extend x b (Fin.castSucc y) = b y := by
  simp [extend]

@[simp] lemma extend_last {n : ℕ} (x : Fin n) (b : Fin n → β) :
    extend x b (Fin.last n) = b x := by
  simp [extend]

/-- **Proposition 10.** With clones in the wider sense, a neutral rule that
    is independent of clones gives two candidates that every ballot ranks
    equal probability zero. -/
theorem prop10 (L : RuleW β) (hic : IndepClonesW L) {n : ℕ} (hn : NeutralW L n)
    (hn' : NeutralW L (n + 1)) {a x : Fin n} (hax : a ≠ x) (p : Multiset (Fin n → β))
    (hp : ∀ b ∈ p, b a = b x) : L n p a = 0 ∧ L n p x = 0 := by
  have h1 : L n p x = L n p a := eq_of_equal hn hp
  set p' := p.map (extend x) with hp'
  have hunc : p'.map unc = p := by
    rw [hp', Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p]
    exact Multiset.map_congr rfl fun b _ => by funext y; simp [unc]
  have hcl : ∀ b ∈ p', b (Fin.last n) = b (Fin.castSucc x) := by
    intro b hb
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
    simp
  have hax' : ∀ b ∈ p', b (Fin.castSucc a) = b (Fin.castSucc x) := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    simpa using hp c hc
  have h2 : L (n + 1) p' (Fin.castSucc x) = L (n + 1) p' (Fin.castSucc a) :=
    eq_of_equal hn' hax'
  have h3 : L (n + 1) p' (Fin.last n) = L (n + 1) p' (Fin.castSucc x) :=
    eq_of_equal hn' (fun b hb => (hcl b hb).symm)
  obtain ⟨hout, hx⟩ := hic n x p' hcl
  have ha := hout a hax
  rw [hunc] at ha hx
  constructor <;> linarith

end Prop10

/-! ### The remark on sets of winners -/

section Winners

variable {m : ℕ}

/-- A voter's favourite among the winners W: the first member of W on the
    ballot. -/
def fav (W : Finset (Fin m)) (b : List (Fin m)) : Option (Fin m) :=
  b.find? (fun y => decide (y ∈ W))

/-- A rule that gives every profile a set of winners. -/
abbrev WinnersRule := ∀ m, Multiset (List (Fin m)) → Finset (Fin m)

/-- The set of winners is independent of clones as a set. -/
def WinnersIndep (W : WinnersRule) : Prop :=
  ∀ m (x : Fin m) (p : Multiset (List (Fin (m + 1)))), ValidP p → (∀ b ∈ p, IsClone x b) →
    (∀ y : Fin m, y ≠ x → (Fin.castSucc y ∈ W (m + 1) p ↔ y ∈ W m (p.map (unclone x)))) ∧
    ((Fin.castSucc x ∈ W (m + 1) p ∨ Fin.last m ∈ W (m + 1) p) ↔ x ∈ W m (p.map (unclone x)))

/-- Ties broken by a random voter's favourite among the winners. -/
noncomputable def favRule (W : WinnersRule) : ∀ m, Rule m := fun m p y =>
  (p.countP (fun b => fav (W m p) b = some y) : ℝ) / p.card

lemma merge_last (x : Fin m) : merge x (Fin.last m) = x := by
  simp [merge]

lemma merge_castSucc' (x y : Fin m) : merge x (Fin.castSucc y) = y := by
  simp [merge]

lemma countP_or_disj {γ : Type*} (s : Multiset γ) (P Q : γ → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a ∈ s, ¬(P a ∧ Q a)) :
    s.countP P + s.countP Q = s.countP (fun a => P a ∨ Q a) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have ha := h a (Multiset.mem_cons_self a s)
    simp only [Multiset.countP_cons]
    by_cases hP : P a <;> by_cases hQ : Q a <;> simp_all <;> omega

/-- On a list without either clone, the favourite commutes with the
    merge. -/
lemma find_map_merge {W' : Finset (Fin (m + 1))} {W : Finset (Fin m)} {x : Fin m}
    (hW : ∀ y : Fin m, y ≠ x → (Fin.castSucc y ∈ W' ↔ y ∈ W)) (l : List (Fin (m + 1)))
    (hl : ∀ z ∈ l, z ≠ Fin.last m ∧ z ≠ Fin.castSucc x) :
    (l.map (merge x)).find? (fun y => decide (y ∈ W)) =
      (l.find? (fun y => decide (y ∈ W'))).map (merge x) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := hl z (by simp)
    have ih := ih (fun w hw => hl w (by simp [hw]))
    obtain ⟨y, rfl⟩ : ∃ y, z = Fin.castSucc y :=
      ⟨Fin.castPred z hz.1, (Fin.castSucc_castPred z hz.1).symm⟩
    have hyx : y ≠ x := fun h => hz.2 (by rw [h])
    have hiff := hW y hyx
    simp only [List.map_cons, List.find?_cons, merge_castSucc']
    by_cases hy : y ∈ W
    · simp [hy, hiff.2 hy, merge_castSucc']
    · have : Fin.castSucc y ∉ W' := fun h => hy (hiff.1 h)
      simp [hy, this, ih]

lemma unclone_split (x : Fin m) (l₁ l₂ : List (Fin (m + 1))) (c d : Fin (m + 1))
    (hcd : ({c, d} : Finset _) = {Fin.castSucc x, Fin.last m})
    (h₁ : ∀ z ∈ l₁, z ≠ Fin.last m) (h₂ : ∀ z ∈ l₂, z ≠ Fin.last m) :
    unclone x (l₁ ++ c :: d :: l₂) = l₁.map (merge x) ++ x :: l₂.map (merge x) := by
  have hc : c = Fin.castSucc x ∧ d = Fin.last m ∨ c = Fin.last m ∧ d = Fin.castSucc x := by
    have hc : c ∈ ({Fin.castSucc x, Fin.last m} : Finset _) := hcd ▸ by simp
    have hd : d ∈ ({Fin.castSucc x, Fin.last m} : Finset _) := hcd ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · have := congrArg (Fin.last m ∈ ·) hcd
      simp at this
      exact absurd this (Fin.castSucc_ne_last x).symm
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have := congrArg (Fin.castSucc x ∈ ·) hcd
      simp at this
  have f₁ : l₁.filter (fun y => !decide (y = Fin.last m)) = l₁ :=
    List.filter_eq_self.2 (fun z hz => by simpa using h₁ z hz)
  have f₂ : l₂.filter (fun y => !decide (y = Fin.last m)) = l₂ :=
    List.filter_eq_self.2 (fun z hz => by simpa using h₂ z hz)
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [unclone, List.filter_append, f₁, f₂, merge_castSucc', Fin.castSucc_ne_last]

/-- A voter's favourite in the profile without the clones is the merge of
    the voter's favourite in the profile with them. -/
theorem fav_unclone {W' : Finset (Fin (m + 1))} {W : Finset (Fin m)} {x : Fin m}
    (hW : ∀ y : Fin m, y ≠ x → (Fin.castSucc y ∈ W' ↔ y ∈ W))
    (hx : (Fin.castSucc x ∈ W' ∨ Fin.last m ∈ W') ↔ x ∈ W) {b : List (Fin (m + 1))}
    (hb : ValidB b) (hcl : IsClone x b) : fav W (unclone x b) = (fav W' b).map (merge x) := by
  obtain ⟨l₁, l₂, h⟩ := hcl
  have key : ∀ c d, ({c, d} : Finset _) = {Fin.castSucc x, Fin.last m} →
      b = l₁ ++ c :: d :: l₂ → fav W (unclone x b) = (fav W' b).map (merge x) := by
    intro c d hcd rfl
    have hnd := hb.1
    have hc : c ∈ ({Fin.castSucc x, Fin.last m} : Finset _) := hcd ▸ by simp
    have hd : d ∈ ({Fin.castSucc x, Fin.last m} : Finset _) := hcd ▸ by simp
    have hcd' : c ≠ d := by
      intro e; subst e
      exact (List.nodup_append.1 hnd).2.1 |> fun h => by simp at h
    -- the members of l₁ and l₂ are neither clone
    have hother : ∀ z ∈ l₁ ++ l₂, z ≠ c ∧ z ≠ d := by
      intro z hz
      rw [List.nodup_append] at hnd
      rcases List.mem_append.1 hz with hz | hz
      · exact ⟨fun e => hnd.2.2 z hz c (by simp) e, fun e => hnd.2.2 z hz d (by simp) e⟩
      · have h2 := hnd.2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at h2
        exact ⟨fun e => h2.1.2 (e ▸ hz), fun e => h2.2.1 (e ▸ hz)⟩
    have hcx : ∀ z, z ≠ c ∧ z ≠ d → z ≠ Fin.last m ∧ z ≠ Fin.castSucc x := by
      intro z ⟨h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      constructor
      · rintro rfl
        rcases hc with hc | hc <;> rcases hd with hd | hd
        · exact hcd' (hc.trans hd.symm)
        · exact h2 hd.symm
        · exact h1 hc.symm
        · exact hcd' (hc.trans hd.symm)
      · rintro rfl
        rcases hc with hc | hc <;> rcases hd with hd | hd
        · exact hcd' (hc.trans hd.symm)
        · exact h1 hc.symm
        · exact h2 hd.symm
        · exact hcd' (hc.trans hd.symm)
    have g₁ : ∀ z ∈ l₁, z ≠ Fin.last m ∧ z ≠ Fin.castSucc x :=
      fun z hz => hcx z (hother z (by simp [hz]))
    have g₂ : ∀ z ∈ l₂, z ≠ Fin.last m ∧ z ≠ Fin.castSucc x :=
      fun z hz => hcx z (hother z (by simp [hz]))
    rw [unclone_split x l₁ l₂ c d hcd (fun z hz => (g₁ z hz).1) (fun z hz => (g₂ z hz).1)]
    have hmc : merge x c = x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact merge_castSucc' x x
      · exact merge_last x
    have hmd : merge x d = x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact merge_castSucc' x x
      · exact merge_last x
    have hxW : (c ∈ W' ∨ d ∈ W') ↔ x ∈ W := by
      rw [← hx]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact absurd rfl hcd'
      · rfl
      · exact or_comm
      · exact absurd rfl hcd'
    unfold fav
    rw [List.find?_append, List.find?_append, find_map_merge hW l₁ g₁]
    cases hf : l₁.find? (fun y => decide (y ∈ W')) with
    | some z => simp
    | none =>
      simp only [Option.map_none, Option.none_or, List.find?_cons, find_map_merge hW l₂ g₂]
      by_cases hcW : c ∈ W'
      · have : x ∈ W := hxW.1 (Or.inl hcW)
        simp [hcW, this, hmc]
      by_cases hdW : d ∈ W'
      · have : x ∈ W := hxW.1 (Or.inr hdW)
        simp [hcW, hdW, this, hmd]
      · have : x ∉ W := fun h => (hxW.2 h).elim hcW hdW
        simp [hcW, hdW, this]
  rcases h with h | h
  · exact key _ _ rfl h
  · exact key _ _ (Finset.pair_comm _ _) h

/-- **The remark on sets of winners.** If the set of winners is independent
    of clones as a set, breaking ties by a random voter's favourite among
    the winners gives a family of rules that is independent of clones. -/
theorem remark_winners (W : WinnersRule) (hW : WinnersIndep W) : IndepClones (favRule W) := by
  intro m x p hp hcl
  obtain ⟨hout, hx⟩ := hW m x p hp hcl
  have hf : ∀ b ∈ p, fav (W m (p.map (unclone x))) (unclone x b) =
      (fav (W (m + 1) p) b).map (merge x) :=
    fun b hb => fav_unclone hout hx (hp b hb) (hcl b hb)
  have hcard : (p.map (unclone x)).card = p.card := Multiset.card_map _ _
  constructor
  · intro y hy
    simp only [favRule, hcard, Multiset.countP_map]
    congr 2
    rw [Multiset.countP_eq_card_filter]
    congr 1
    apply Multiset.filter_congr
    intro b hb
    rw [hf b hb]
    constructor
    · intro h; simp [h, merge_castSucc']
    · intro h
      obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 h
      rw [hz]
      congr 1
      by_cases hzl : z = Fin.last m
      · subst hzl; rw [merge_last] at hzy; exact absurd hzy.symm hy
      · rw [← Fin.castSucc_castPred z hzl, merge_castSucc'] at hzy
        rw [← Fin.castSucc_castPred z hzl, hzy]
  · simp only [favRule, hcard, Multiset.countP_map]
    rw [← add_div]
    congr 1
    rw [← Nat.cast_add, countP_or_disj]
    · congr 1
      rw [Multiset.countP_eq_card_filter]
      congr 1
      apply Multiset.filter_congr
      intro b hb
      rw [hf b hb]
      constructor
      · rintro (h | h) <;> simp [h, merge_castSucc', merge_last]
      · intro h
        obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 h
        rw [hz]
        by_cases hzl : z = Fin.last m
        · exact Or.inr (by rw [hzl])
        · left
          rw [← Fin.castSucc_castPred z hzl, merge_castSucc'] at hzx
          rw [← Fin.castSucc_castPred z hzl, hzx]
    · intro b _ ⟨h1, h2⟩
      rw [h1] at h2
      exact Fin.castSucc_ne_last x (Option.some_injective _ h2)

end Winners

end ClonesWinners
