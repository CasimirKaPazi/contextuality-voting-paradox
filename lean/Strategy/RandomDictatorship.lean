/-
  Gibbard's random dictatorship theorem (Gibbard 1977, the corollary of the
  main theorem), with the proof of Duggan (1996, "A geometric proof of
  Gibbard's random dictatorship theorem", Economic Theory 7, 365–369): with at
  least three alternatives, a random rule on profiles of strict rankings that
  is SD-strategy-proof and unanimous is a mixture of dictatorships. Finitely
  many voters and alternatives; encoding as in `GSScenario.lean` and
  `GSCorollary.lean` (rankings `PathPinning.Rk`, `SDSPRule`, `Unanimous`,
  `IsMixtureDict`).

  The steps follow Duggan's lemmas.
  * `locality` (Lemmas 1 and 2): when a voter swaps an alternative h with the
    alternative j directly below it (`swapRk`, `Adj`), only h and j change, and
    j gains what h loses. Here from SD-strategy-proofness directly: in both
    directions it gives equal probability to every common upper set of the two
    ballots (`common_upper`), and the upper sets of the alternatives off the
    pair do not change.
  * `tops_only` (Lemma 4): the lottery depends on a voter's ballot only through
    its top. As in Duggan, the other voters raise the common top j one step at
    a time, and unanimity closes the argument; the induction runs on the number
    of places j stands below the top for the others (`far`). The coordinate of
    j agrees for the two ballots at every step, by `common_upper`.
  * `option`, `E_all` (Lemma 5): moving voter i's top from k to l moves one
    weight E from k to l, the same for every pair, by three alternatives.
  * `E_update` (Lemma 6): the weight of voter i does not depend on the others.
    By `tops_only`, a change of another voter's ballot is one swap of the top
    two (`ballot_swap`, `adj_ballot`), and a coordinate off that pair is
    unchanged; `const_of_update` passes to all profiles.
  * `random_dictatorship` (Lemma 7 and the Corollary): moving the voters one by
    one from a common top to their own ballots, the lottery is the sum of the
    weights at the voters' tops, and the weights sum to one by unanimity.
  * `cor2_models`: Corollary 2 of *Gibbard–Satterthwaite as a Scenario*
    (`notes/strategy/gibbard-satterthwaite-scenario.md`) without the hypothesis
    `GSCorollary.Gibbard1977`: the unanimous families of marginals of
    empirical models are exactly the mixtures of dictatorships.

  Duggan assumes strategy-proofness for every expected utility consistent with
  the ranking and citizens' sovereignty; here SD-strategy-proofness, which is
  the same, and unanimity, which Duggan derives from sovereignty (his Lemma 3).
  Not here: Gibbard's full characterisation (mixtures of unilateral and duple
  rules), which `ContextualFraction.lean` takes as a hypothesis and
  `Gibbard1977.lean` proves for three alternatives.
-/

module

public import Strategy.GSCorollary

@[expose] public section

open Finset GSScenario GSCorollary

namespace RandomDictatorship

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

local notation "Rk" => PathPinning.Rk

/-! ### Swapping two alternatives, upper sets -/

/-- The ranking ρ with x and y exchanged. -/
def swapRk (ρ : Rk α) (x y : α) : Rk α :=
  ⟨fun u v => ρ.1 (Equiv.swap x y u) (Equiv.swap x y v),
    ⟨fun _ => PathPinning.irrefl ρ _, fun _ _ _ h1 h2 => PathPinning.trans' ρ h1 h2,
      fun _ _ huv => PathPinning.total ρ ((Equiv.swap x y).injective.ne huv)⟩⟩

/-- h is directly above j in ρ. -/
def Adj (ρ : Rk α) (h j : α) : Prop :=
  ρ.1 h j = true ∧ ∀ z, ρ.1 h z = true → ρ.1 z j = true → False

lemma adj_ne {ρ : Rk α} {h j : α} (hadj : Adj ρ h j) : h ≠ j := fun e => by
  subst e; have := hadj.1; rw [PathPinning.irrefl] at this; simp at this

/-- The alternatives above z. -/
def up (ρ : Rk α) (z : α) : Finset α := univ.filter fun y => ρ.1 y z = true

lemma mem_up {ρ : Rk α} {z y : α} : y ∈ up ρ z ↔ ρ.1 y z = true := by simp [up]

lemma up_upper (ρ : Rk α) (z : α) : Rankings.UpR ρ (up ρ z) := fun a b hb hab => by
  rw [mem_up] at hb ⊢; exact PathPinning.trans' ρ hab hb

lemma upE_upper (ρ : Rk α) (z : α) : Rankings.UpR ρ (insert z (up ρ z)) := fun a b hb hab => by
  rcases mem_insert.mp hb with rfl | hb
  · exact mem_insert_of_mem (mem_up.mpr hab)
  · exact mem_insert_of_mem (up_upper ρ z a b hb hab)

lemma not_mem_up (ρ : Rk α) (z : α) : z ∉ up ρ z := by
  rw [mem_up, PathPinning.irrefl]; simp

/-- Swapping an adjacent pair changes nothing about the alternatives off the pair. -/
lemma swap_off {ρ : Rk α} {h j z : α} (hadj : Adj ρ h j) (hz : z ≠ h) (hz' : z ≠ j) (y : α) :
    (swapRk ρ h j).1 y z = ρ.1 y z := by
  show ρ.1 (Equiv.swap h j y) (Equiv.swap h j z) = ρ.1 y z
  rw [Equiv.swap_apply_of_ne_of_ne hz hz']
  by_cases hyh : y = h
  · subst hyh
    rw [Equiv.swap_apply_left]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hjz; exact PathPinning.trans' ρ hadj.1 hjz
    · intro hhz
      rcases PathPinning.total ρ (Ne.symm hz') with h1 | h1
      · exact h1
      · exact absurd (hadj.2 z hhz h1) id
  · by_cases hyj : y = j
    · subst hyj
      rw [Equiv.swap_apply_right]
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hhz
        rcases PathPinning.total ρ (Ne.symm hz') with h1 | h1
        · exact h1
        · exact absurd (hadj.2 z hhz h1) id
      · intro hjz; exact PathPinning.trans' ρ hadj.1 hjz
    · rw [Equiv.swap_apply_of_ne_of_ne hyh hyj]

lemma up_swap_off {ρ : Rk α} {h j z : α} (hadj : Adj ρ h j) (hz : z ≠ h) (hz' : z ≠ j) :
    up (swapRk ρ h j) z = up ρ z := by
  ext y; rw [mem_up, mem_up, swap_off hadj hz hz' y]

lemma up_swap_j {ρ : Rk α} {h j : α} (hadj : Adj ρ h j) : up (swapRk ρ h j) j = up ρ h := by
  ext y
  rw [mem_up, mem_up]
  show ρ.1 (Equiv.swap h j y) (Equiv.swap h j j) = true ↔ _
  rw [Equiv.swap_apply_right]
  by_cases hyh : y = h
  · subst hyh; rw [Equiv.swap_apply_left, PathPinning.asymm ρ hadj.1, PathPinning.irrefl]
  · by_cases hyj : y = j
    · subst hyj; rw [Equiv.swap_apply_right, PathPinning.irrefl]
      simp [PathPinning.asymm ρ hadj.1]
    · rw [Equiv.swap_apply_of_ne_of_ne hyh hyj]

lemma up_h {ρ : Rk α} {h j : α} (hadj : Adj ρ h j) : up ρ h = (up ρ j).erase h := by
  ext y
  rw [mem_erase, mem_up, mem_up]
  constructor
  · intro hyh
    exact ⟨fun e => by subst e; rw [PathPinning.irrefl] at hyh; simp at hyh,
      PathPinning.trans' ρ hyh hadj.1⟩
  · rintro ⟨hne, hyj⟩
    rcases PathPinning.total ρ hne with h1 | h1
    · exact h1
    · exact absurd (hadj.2 y h1 hyj) id

/-! ### Strategy-proofness: common upper sets and locality -/

variable {L : Prof ι α → α → ℝ}

omit [Fintype ι] in
/-- SD-strategy-proofness in both directions: a set that is an upper set of two
    ballots has the same probability under both. -/
lemma common_upper (hL : SDSPRule L) (π : Prof ι α) (i : ι) {ρ ρ' : Rk α} {U : Finset α}
    (hU : Rankings.UpR ρ U) (hU' : Rankings.UpR ρ' U) :
    ∑ a ∈ U, L (Function.update π i ρ) a = ∑ a ∈ U, L (Function.update π i ρ') a :=
  le_antisymm (hL π i ρ' ρ U hU') (hL π i ρ ρ' U hU)

/-- The probability of a single alternative, as the difference of two upper sets. -/
lemma single_eq (f : α → ℝ) (ρ : Rk α) (z : α) :
    f z = ∑ a ∈ insert z (up ρ z), f a - ∑ a ∈ up ρ z, f a := by
  rw [sum_insert (not_mem_up ρ z)]; ring

omit [Fintype ι] in
/-- **Locality** (Duggan, Lemmas 1 and 2): when voter i swaps h with the
    alternative j directly below it, only the probabilities of h and j change,
    and j gains what h loses. -/
lemma locality (hL : SDSPRule L) (hL1 : ∀ π, ∑ x, L π x = 1) (π : Prof ι α) (i : ι)
    {ρ : Rk α} {h j : α} (hadj : Adj ρ h j) :
    ∃ ε, 0 ≤ ε ∧ ∀ z, L (Function.update π i (swapRk ρ h j)) z =
      L (Function.update π i ρ) z + (if z = j then ε else if z = h then -ε else 0) := by
  have hhj : h ≠ j := adj_ne hadj
  set ρ' := swapRk ρ h j
  set P := Function.update π i ρ
  set P' := Function.update π i ρ'
  have hoff : ∀ z, z ≠ h → z ≠ j → L P' z = L P z := fun z hz hz' => by
    rw [single_eq (L P') ρ z, single_eq (L P) ρ z]
    have e1 := common_upper hL π i (ρ := ρ) (ρ' := ρ') (upE_upper ρ z)
      (by rw [← up_swap_off hadj hz hz']; exact upE_upper ρ' z)
    have e2 := common_upper hL π i (ρ := ρ) (ρ' := ρ') (up_upper ρ z)
      (by rw [← up_swap_off hadj hz hz']; exact up_upper ρ' z)
    rw [e1, e2]
  -- j does not lose
  have hj : L P j ≤ L P' j := by
    have hjh : j ∉ up ρ h := by rw [mem_up, PathPinning.asymm ρ hadj.1]; simp
    have hU' : Rankings.UpR ρ' (insert j (up ρ h)) := by
      rw [← up_swap_j hadj]; exact upE_upper ρ' j
    have h1 := hL π i ρ' ρ _ hU'
    have h2 := common_upper hL π i (ρ := ρ) (ρ' := ρ') (up_upper ρ h)
      (by rw [← up_swap_j hadj]; exact up_upper ρ' j)
    rw [sum_insert hjh, sum_insert hjh] at h1
    linarith
  refine ⟨L P' j - L P j, by linarith, fun z => ?_⟩
  by_cases hzj : z = j
  · subst hzj; simp
  by_cases hzh : z = h
  · subst hzh
    simp only [hzj, ↓reduceIte]
    have s1 := hL1 P'
    have s2 := hL1 P
    rw [← add_sum_erase _ _ (mem_univ z), ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hhj, mem_univ j⟩)] at s1 s2
    have : ∑ x ∈ ((univ : Finset α).erase z).erase j, L P' x =
        ∑ x ∈ ((univ : Finset α).erase z).erase j, L P x :=
      sum_congr rfl fun x hx => by
        rw [mem_erase, mem_erase] at hx
        exact hoff x hx.2.1 hx.1
    linarith
  · simp only [hzj, hzh, ↓reduceIte, add_zero]; exact hoff z hzh hzj

/-! ### Tops only -/

lemma isTop_iff_up {σ : Rk α} {j : α} : IsTop σ j ↔ up σ j = ∅ := by
  constructor
  · intro h
    ext y
    simp only [mem_up, Finset.notMem_empty, iff_false]
    intro hy
    by_cases e : y = j
    · subst e; rw [PathPinning.irrefl] at hy; simp at hy
    · rw [PathPinning.asymm σ (h y e)] at hy; simp at hy
  · intro h y hy
    rcases PathPinning.total σ hy with h1 | h1
    · have : y ∈ up σ j := mem_up.mpr h1
      rw [h] at this; simp at this
    · exact h1

lemma upper_top {σ : Rk α} {j : α} (h : IsTop σ j) : Rankings.UpR σ {j} := fun a b hb hab => by
  rw [mem_singleton] at hb ⊢
  subst hb
  by_contra e
  rw [PathPinning.asymm σ (h a e)] at hab; simp at hab

omit [Fintype ι] [DecidableEq ι] in
/-- Under unanimity, a profile on which every voter has top j gives j for sure. -/
lemma unan_eq (hL0 : ∀ π x, 0 ≤ L π x) (hL1 : ∀ π, ∑ x, L π x = 1) (hU : Unanimous L)
    {P : Prof ι α} {j : α} (hall : ∀ k, IsTop (P k) j) (z : α) :
    L P z = if z = j then 1 else 0 := by
  have hj := hU P j hall
  split_ifs with hz
  · subst hz; exact hj
  · have s := hL1 P
    rw [← add_sum_erase _ _ (mem_univ j), hj] at s
    have h0 : ∑ x ∈ univ.erase j, L P x = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun x _ => hL0 P x)).mp h0 z
      (mem_erase.mpr ⟨hz, mem_univ z⟩)

/-- The alternative directly above j, if j is not on top. -/
lemma exists_adj (σ : Rk α) (j : α) (hne : (up σ j).Nonempty) : ∃ h, Adj σ h j := by
  obtain ⟨h, hh, hmax⟩ := exists_max_image (up σ j) (Rankings.pos σ) hne
  refine ⟨h, mem_up.mp hh, fun z hz hzj => ?_⟩
  have := hmax z (mem_up.mpr hzj)
  have := Rankings.pos_lt_of σ hz
  omega

/-- How far j is from the top, summed over the voters other than i. -/
def far (π : Prof ι α) (i : ι) (j : α) : ℕ := ∑ g ∈ univ.erase i, (up (π g) j).card

lemma far_swap (π : Prof ι α) {i g : ι} (hg : g ≠ i) {h j : α} (hadj : Adj (π g) h j) :
    far (Function.update π g (swapRk (π g) h j)) i j + 1 = far π i j := by
  have hgm : g ∈ univ.erase i := mem_erase.mpr ⟨hg, mem_univ g⟩
  unfold far
  rw [← add_sum_erase _ _ hgm, ← add_sum_erase _ _ hgm, Function.update_self, up_swap_j hadj,
    up_h hadj]
  have hc : ((up (π g) j).erase h).card + 1 = (up (π g) j).card :=
    card_erase_add_one (mem_up.mpr hadj.1)
  have : ∑ x ∈ (univ.erase i).erase g, (up (Function.update π g (swapRk (π g) h j) x) j).card =
      ∑ x ∈ (univ.erase i).erase g, (up (π x) j).card :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (mem_erase.mp hx).1]
  omega

/-- Two lotteries summing to one that agree off one alternative agree. -/
lemma eq_of_off {p q : α → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (a : α)
    (h : ∀ z, z ≠ a → p z = q z) : p = q := by
  funext z
  by_cases hz : z = a
  · subst hz
    rw [← add_sum_erase _ _ (mem_univ z)] at hp hq
    have : ∑ x ∈ univ.erase z, p x = ∑ x ∈ univ.erase z, q x :=
      sum_congr rfl fun x hx => h x (mem_erase.mp hx).1
    linarith
  · exact h z hz

/-- **Tops only** (Duggan, Lemma 4): the lottery depends on a voter's ballot
    only through its top. -/
theorem tops_only (hL : SDSPRule L) (hL0 : ∀ π x, 0 ≤ L π x) (hL1 : ∀ π, ∑ x, L π x = 1)
    (hU : Unanimous L) (π : Prof ι α) (i : ι) {ρ ρ' : Rk α} {j : α} (hρ : IsTop ρ j)
    (hρ' : IsTop ρ' j) : L (Function.update π i ρ) = L (Function.update π i ρ') := by
  suffices H : ∀ n (π : Prof ι α), far π i j = n →
      L (Function.update π i ρ) = L (Function.update π i ρ') from H _ π rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro π hn
  by_cases hall : ∀ g, g ≠ i → up (π g) j = ∅
  · have h1 : ∀ σ : Rk α, IsTop σ j → ∀ k, IsTop (Function.update π i σ k) j := fun σ hσ k => by
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact hσ
      · rw [Function.update_of_ne hk]; exact isTop_iff_up.mpr (hall k hk)
    funext z
    rw [unan_eq hL0 hL1 hU (h1 ρ hρ) z, unan_eq hL0 hL1 hU (h1 ρ' hρ') z]
  push Not at hall
  obtain ⟨g, hg, hne⟩ := hall
  obtain ⟨h, hadj⟩ := exists_adj (π g) j hne
  have hfs := far_swap π hg hadj
  set π' := Function.update π g (swapRk (π g) h j)
  have hlt : far π' i j < n := by omega
  have hih := ih _ hlt π' rfl
  -- moving voter g at both ballots of i
  have hmove : ∀ σ : Rk α, ∀ z, z ≠ h → z ≠ j →
      L (Function.update π' i σ) z = L (Function.update π i σ) z := fun σ z hz hz' => by
    have hP : Function.update π' i σ =
        Function.update (Function.update π i σ) g (swapRk (Function.update π i σ g) h j) := by
      rw [Function.update_of_ne hg]
      exact (Function.update_comm (Ne.symm hg) _ _ _).symm
    have hadj' : Adj (Function.update π i σ g) h j := by rwa [Function.update_of_ne hg]
    obtain ⟨ε, -, hε⟩ := locality hL hL1 (Function.update π i σ) g hadj'
    rw [hP, hε z, Function.update_eq_self]
    simp [hz, hz']
  -- j has the same probability under both ballots of i
  have hj : L (Function.update π i ρ) j = L (Function.update π i ρ') j := by
    have := common_upper hL π i (upper_top hρ) (upper_top hρ')
    simpa using this
  apply eq_of_off (hL1 _) (hL1 _) h
  intro z hz
  by_cases hzj : z = j
  · subst hzj; exact hj
  · rw [← hmove ρ z hz hzj, ← hmove ρ' z hz hzj, hih]

/-! ### Ballots with a prescribed top two -/

lemma isTop_ballot2 (a b : α) : IsTop (GSTopTwo.ballot a b) a := by
  intro y hy
  unfold GSTopTwo.ballot
  rw [Rankings.toRk_apply]
  unfold GSTopTwo.hmap
  split_ifs <;> simp_all

lemma ballot_swap {a b : α} (hab : a ≠ b) :
    GSTopTwo.ballot b a = swapRk (GSTopTwo.ballot a b) a b := by
  have e : ∀ u, GSTopTwo.hmap a b (Equiv.swap a b u) = GSTopTwo.hmap b a u := fun u => by
    unfold GSTopTwo.hmap
    by_cases hua : u = a
    · subst hua; simp [hab, Ne.symm hab]
    · by_cases hub : u = b
      · subst hub; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hua hub]; simp [hua, hub]
  apply Subtype.ext
  funext u v
  show decide (GSTopTwo.hmap b a u < GSTopTwo.hmap b a v) =
    decide (GSTopTwo.hmap a b (Equiv.swap a b u) < GSTopTwo.hmap a b (Equiv.swap a b v))
  rw [e, e]

lemma adj_ballot {a b : α} (hab : a ≠ b) : Adj (GSTopTwo.ballot a b) a b := by
  refine ⟨GSTopTwo.ballot_ab hab, fun z h1 h2 => ?_⟩
  unfold GSTopTwo.ballot at h1 h2
  rw [Rankings.toRk_apply] at h1 h2
  unfold GSTopTwo.hmap at h1 h2
  split_ifs at h1 h2 <;> simp_all

/-! ### Option sets (Duggan, Lemma 5) -/

/-- The lottery when voter i has top x, the others as in π. -/
noncomputable def C (L : Prof ι α → α → ℝ) (π : Prof ι α) (i : ι) (x : α) : α → ℝ :=
  L (Function.update π i (GSTopTwo.ballot x x))

/-- The weight of the step from top k to top l. -/
noncomputable def E (L : Prof ι α → α → ℝ) (π : Prof ι α) (i : ι) (k l : α) : ℝ := C L π i l l - C L π i k l

section Options

variable (hL : SDSPRule L) (hL0 : ∀ π x, 0 ≤ L π x) (hL1 : ∀ π, ∑ x, L π x = 1)
  (hU : Unanimous L)
include hL hL0 hL1 hU

lemma C_top (π : Prof ι α) (i : ι) {ρ : Rk α} {x : α} (hρ : IsTop ρ x) :
    L (Function.update π i ρ) = C L π i x :=
  tops_only hL hL0 hL1 hU π i hρ (isTop_ballot x)

/-- From top k to top l, only k and l change, by the weight E k l ≥ 0. -/
lemma pairE (π : Prof ι α) (i : ι) {k l : α} (hkl : k ≠ l) :
    0 ≤ E L π i k l ∧ ∀ z, C L π i l z - C L π i k z =
      if z = l then E L π i k l else if z = k then -E L π i k l else 0 := by
  obtain ⟨ε, hε0, hε⟩ := locality hL hL1 π i (adj_ballot hkl)
  rw [← ballot_swap hkl, C_top hL hL0 hL1 hU π i (isTop_ballot2 l k),
    C_top hL hL0 hL1 hU π i (isTop_ballot2 k l)] at hε
  have hE : E L π i k l = ε := by unfold E; rw [hε l]; simp
  refine ⟨hE ▸ hε0, fun z => ?_⟩
  rw [hε z, hE]
  split_ifs <;> ring

lemma E_symm (π : Prof ι α) (i : ι) {k l : α} (hkl : k ≠ l) : E L π i k l = E L π i l k := by
  have h := (pairE hL hL0 hL1 hU π i (Ne.symm hkl)).2 l
  simp only [Ne.symm hkl, ↓reduceIte] at h
  unfold E at h ⊢
  linarith

lemma E_rule (π : Prof ι α) (i : ι) {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    E L π i a b = E L π i b c := by
  have h1 := (pairE hL hL0 hL1 hU π i hbc).2 b
  have h2 := (pairE hL hL0 hL1 hU π i hab).2 b
  have h3 := (pairE hL hL0 hL1 hU π i hac).2 b
  simp only [hbc, Ne.symm hab, ↓reduceIte] at h1 h2 h3
  linarith

lemma E_all (π : Prof ι α) (i : ι) {k l p q : α} (hkl : k ≠ l) (hpq : p ≠ q) :
    E L π i k l = E L π i p q := by
  have second : ∀ {a b c : α}, a ≠ b → a ≠ c → E L π i a b = E L π i a c := by
    intro a b c hab hac
    by_cases hbc : b = c
    · rw [hbc]
    · rw [E_symm hL hL0 hL1 hU π i hab]
      exact E_rule hL hL0 hL1 hU π i (Ne.symm hab) hac hbc
  by_cases hpl : p = l
  · subst hpl
    rw [E_symm hL hL0 hL1 hU π i hkl]
    exact second (Ne.symm hkl) hpq
  · have first : E L π i k l = E L π i p l := by
      by_cases hkp : k = p
      · rw [hkp]
      · rw [E_symm hL hL0 hL1 hU π i hkl, second (Ne.symm hkl) (Ne.symm hpl),
          E_symm hL hL0 hL1 hU π i (Ne.symm hpl)]
    rw [first]
    exact second hpl hpq

/-- **Option sets** (Duggan, Lemma 5): moving voter i's top from a₀ to x
    moves the weight E a₀ a₁ from a₀ to x. -/
lemma option (π : Prof ι α) (i : ι) {a₀ a₁ : α} (h01 : a₀ ≠ a₁) (x z : α) :
    C L π i x z = C L π i a₀ z +
      E L π i a₀ a₁ * ((if z = x then 1 else 0) - (if z = a₀ then 1 else 0)) := by
  by_cases hx : x = a₀
  · subst hx; ring
  have h := (pairE hL hL0 hL1 hU π i (Ne.symm hx)).2 z
  rw [E_all hL hL0 hL1 hU π i (Ne.symm hx) h01] at h
  split_ifs at h ⊢ with h1 h2 <;> subst_vars <;> first | (exfalso; tauto) | linarith

/-! ### The weights do not depend on the other voters (Duggan, Lemma 6) -/

omit hL hL0 hL1 hU in
lemma exists_third (h3 : 3 ≤ Fintype.card α) (s t : α) : ∃ p, p ≠ s ∧ p ≠ t := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset α) ⊆ {s, t} := fun p _ => by
    by_cases hps : p = s
    · simp [hps]
    · simp [h p hps]
  have h1 := card_le_card hsub
  have h2 : ({s, t} : Finset α).card ≤ 2 := card_le_two
  rw [card_univ] at h1
  omega

lemma E_update (h3 : 3 ≤ Fintype.card α) (π : Prof ι α) {i g : ι} (hg : g ≠ i) (σ : Rk α)
    {a₀ a₁ : α} (h01 : a₀ ≠ a₁) :
    E L (Function.update π g σ) i a₀ a₁ = E L π i a₀ a₁ := by
  have : Nonempty α := ⟨a₀⟩
  have hC : ∀ x, C L (Function.update π g σ) i x =
      L (Function.update (Function.update π i (GSTopTwo.ballot x x)) g σ) := fun x => by
    unfold C; rw [Function.update_comm (Ne.symm hg)]
  have hself : ∀ x, Function.update (Function.update π i (GSTopTwo.ballot x x)) g (π g) =
      Function.update π i (GSTopTwo.ballot x x) := fun x => by
    conv_lhs => rw [show π g = Function.update π i (GSTopTwo.ballot x x) g by
      rw [Function.update_of_ne hg]]
    exact Function.update_eq_self _ _
  set s := topOf (π g)
  set t := topOf σ
  -- a coordinate p, outside the move of voter g, on which nothing changes
  have key : ∃ p q, p ≠ q ∧ ∀ x, C L (Function.update π g σ) i x p = C L π i x p := by
    by_cases hst : s = t
    · refine ⟨a₀, a₁, h01, fun x => ?_⟩
      rw [hC, tops_only hL hL0 hL1 hU _ g (topOf_spec σ) (ρ' := π g) (by have := topOf_spec (π g); rwa [show topOf (π g) = topOf σ from hst] at this),
        hself]
      rfl
    · obtain ⟨p, hps, hpt⟩ := exists_third h3 s t
      refine ⟨p, s, hps, fun x => ?_⟩
      set P := Function.update π i (GSTopTwo.ballot x x)
      obtain ⟨ε, -, hε⟩ := locality hL hL1 P g (adj_ballot hst)
      rw [hC, tops_only hL hL0 hL1 hU P g (topOf_spec σ) (isTop_ballot2 t s), ballot_swap hst,
        hε p, tops_only hL hL0 hL1 hU P g (isTop_ballot2 s t) (topOf_spec (π g)), hself]
      simp [hps, hpt]
      rfl
  obtain ⟨p, q, hpq, hp⟩ := key
  rw [E_all hL hL0 hL1 hU _ i h01 (Ne.symm hpq), E_all hL hL0 hL1 hU π i h01 (Ne.symm hpq)]
  unfold E
  rw [hp, hp]

end Options

omit [Fintype ι] in
/-- A function of profiles that no single change of a ballot affects is constant. -/
lemma const_of_update {β γ : Type*} [Finite ι] (f : (ι → β) → γ)
    (hf : ∀ π g b, f (Function.update π g b) = f π) (π π' : ι → β) : f π = f π' := by
  have : Fintype ι := Fintype.ofFinite ι
  have h : ∀ S : Finset ι, f (fun g => if g ∈ S then π' g else π g) = f π := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (fun g => if g ∈ insert a S then π' g else π g) =
          Function.update (fun g => if g ∈ S then π' g else π g) a (π' a) := by
        funext g
        by_cases hga : g = a
        · subst hga; simp
        · simp [hga]
      rw [e, hf, ih]
  have := h univ
  simp only [mem_univ, ↓reduceIte] at this
  exact this.symm

/-! ### The random dictatorship theorem -/

/-- **Gibbard's random dictatorship theorem** (Gibbard 1977, Corollary; the
    proof of Duggan 1996): with at least three alternatives, an SD-strategy-proof
    and unanimous random rule is a mixture of dictatorships. -/
theorem random_dictatorship [Nonempty ι] (h3 : 3 ≤ Fintype.card α)
    (hL0 : ∀ π x, 0 ≤ L π x) (hL1 : ∀ π, ∑ x, L π x = 1) (hL : SDSPRule L)
    (hU : Unanimous L) : IsMixtureDict L := by
  obtain ⟨a₀, a₁, h01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  have : Nonempty α := ⟨a₀⟩
  let π₀ : Prof ι α := fun _ => GSTopTwo.ballot a₀ a₀
  let w : ι → ℝ := fun i => E L π₀ i a₀ a₁
  -- the weight of voter i is the same at every profile
  have hw : ∀ π i, E L π i a₀ a₁ = w i := fun π i =>
    const_of_update (fun π => E L π i a₀ a₁) (fun π g b => by
      by_cases hg : g = i
      · subst hg; unfold E C; simp only [Function.update_idem]
      · exact E_update hL hL0 hL1 hU h3 π hg b h01) π π₀
  have hw0 : ∀ i, 0 ≤ w i := fun i => (pairE hL hL0 hL1 hU π₀ i h01).1
  -- voters move one by one from top a₀ to their own ballots
  have formula : ∀ (π : Prof ι α) (S : Finset ι) (z : α),
      L (fun g => if g ∈ S then π g else GSTopTwo.ballot a₀ a₀) z = (if z = a₀ then 1 else 0) +
        ∑ g ∈ S, w g * ((if z = topOf (π g) then 1 else 0) - (if z = a₀ then 1 else 0)) := by
    intro π S
    induction S using Finset.induction_on with
    | empty =>
      intro z
      simp only [Finset.notMem_empty, ↓reduceIte, sum_empty, add_zero]
      exact unan_eq hL0 hL1 hU (fun _ => isTop_ballot a₀) z
    | insert a S ha ih =>
      intro z
      set Q := fun g => if g ∈ S then π g else GSTopTwo.ballot a₀ a₀
      have e : (fun g => if g ∈ insert a S then π g else GSTopTwo.ballot a₀ a₀) =
          Function.update Q a (π a) := by
        funext g
        by_cases hga : g = a
        · subst hga; simp
        · simp [Q, hga]
      have hQa : Function.update Q a (GSTopTwo.ballot a₀ a₀) = Q := by
        conv_rhs => rw [← Function.update_eq_self a Q]
        simp [Q, ha]
      rw [e, C_top hL hL0 hL1 hU Q a (topOf_spec (π a)), option hL hL0 hL1 hU Q a h01, hw,
        sum_insert ha]
      unfold C
      rw [hQa, ih z]
      ring
  -- the weights sum to one
  have hsum : ∑ i, w i = 1 := by
    let π₁ : Prof ι α := fun _ => GSTopTwo.ballot a₁ a₁
    have h1 := hU π₁ a₁ (fun _ => isTop_ballot a₁)
    have e : (fun g => if g ∈ (univ : Finset ι) then π₁ g else GSTopTwo.ballot a₀ a₀) = π₁ := by
      funext g; simp
    have ht : ∀ g, topOf (π₁ g) = a₁ := fun g => isTop_unique (topOf_spec _) (isTop_ballot a₁)
    have := formula π₁ univ a₁
    rw [e, h1] at this
    simp only [ht, ↓reduceIte, Ne.symm h01, sub_zero, mul_one, zero_add] at this
    exact this.symm
  refine ⟨w, hw0, hsum, fun π x => ?_⟩
  have e : (fun g => if g ∈ (univ : Finset ι) then π g else GSTopTwo.ballot a₀ a₀) = π := by
    funext g; simp
  have := formula π univ x
  rw [e] at this
  rw [this]
  unfold LD
  have htop : ∀ k, IsTop (π k) x ↔ x = topOf (π k) := fun k =>
    ⟨fun h => isTop_unique h (topOf_spec _), fun h => h ▸ topOf_spec _⟩
  simp only [htop, mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have hk : ∀ k, (if x = topOf (π k) then w k else 0) = w k * (if x = topOf (π k) then 1 else 0) :=
    fun k => by split_ifs <;> simp
  rw [sum_congr rfl fun k _ => hk k]
  ring

/-- **Corollary 2 of *Gibbard–Satterthwaite as a Scenario*, without hypothesis.**
    The families of one-profile marginals of empirical models that are
    unanimous are exactly the mixtures of dictatorships
    (`GSCorollary.cor2_models` with the random dictatorship theorem in place of
    Gibbard's characterisation). -/
theorem cor2_models [Nonempty ι] (h3 : 3 ≤ Fintype.card α) {L : Prof ι α → α → ℝ}
    (hL0 : ∀ π x, 0 ≤ L π x) (hL1 : ∀ π, ∑ x, L π x = 1) :
    ((∃ e, Scenarios.Model (GS : Scenarios.Scenario (Prof ι α) α) e ∧ HasMarginals e L) ∧
      Unanimous L) ↔ IsMixtureDict L := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨hm, hun⟩
    exact random_dictatorship h3 hL0 hL1 ((gs_prop1 hL0 hL1).mp hm) hun
  · rintro ⟨lam, h0, h1, hL⟩
    have e : L = LD lam := funext (fun π => funext (fun x => hL π x))
    subst e
    exact ⟨(gs_prop1 hL0 hL1).mpr (sdsp_LD h0), LD_unanimous h1⟩

end RandomDictatorship
