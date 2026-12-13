/-
  Propositions 1 to 5 of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Sections 1 to 4).

  Setting. Candidates are `Fin m`. A ballot is a list of candidates, best
  first; it is a strict ranking (`ValidB`) when it has no repetition and
  length `m`. A profile is a multiset of ballots, so rules are anonymous by
  construction; `ValidP` asks every ballot to be a strict ranking. A rule
  gives a number to every candidate at every profile; `Lottery` asks these to
  sum to one at strict profiles.

  * `pair b`: the ballot `b` with its reverse. A profile is *balanced*
    (`Balanced`) when it is a sum of such pairs.
  * `ECV`: the Equality Criterion, here equality of voters: adding a ballot
    and its reverse to a strict profile never changes the lottery.
  * `Neutral`: renaming the candidates by `τ` renames the lottery.
  * `IndepClones`: independence of clones for a pair of clones. A ballot on
    `m + 1` candidates clones candidate `x` of `m` with the new candidate
    `Fin.last m` when the two are adjacent in it (`IsClone`); merging them
    (`unclone`, removing the new candidate) gives a ballot on `m` candidates. At a profile of such
    ballots, every other candidate keeps its probability and the two clones
    together get the probability of `x`. Asking this only for pairs of clones
    makes the hypothesis weaker than independence of clones, and so the
    impossibility stronger.

  Results.
  * `prop1`: a neutral lottery rule satisfying EC-V gives the uniform lottery
    `1/m` at every balanced profile. All balanced profiles have one lottery
    (`balanced_eq`), a renaming of a balanced profile is balanced, so the
    lottery is fixed by every renaming.
  * `prop2`: no family of rules, one for each number of candidates, is
    neutral, a lottery, EC-V and independent of clones. Only two and three
    candidates are used (`prop2_sizes`): {ab, ba} gives a one half, its clone
    {a a′ b, b a′ a} gives a, a′ and b one third each. The count from m − 1
    to m candidates, 2/m for the cloned group against 1/(m − 1), for every
    m − 1 ≥ 2 (`prop2_count`).

  * `prop4`: for a neutral lottery rule independent of clones, with three or
    more candidates, every profile {b, b̃} is a tie (not `Settled`). If it were
    settled, its lottery would be fixed by every renaming (`settled_fixed`),
    so uniform; rename b so that its top two are the clones (`exists_perm`,
    `tgt`), merge them, and the renaming that reverses the merged ballot
    (`pair_rev_fixed`) gives its top, which carries two shares, the
    probability of its bottom, which carries one.

  * `prop3`, `prop3_const` (Proposition 3): a rule that is a function F of
    the vote shares (`share`) at nonempty profiles, satisfies EC-V and is
    continuous in the shares at those of one pair {b, b̃} gives every
    nonempty strict profile the lottery of that pair. Adding k pairs keeps
    the lottery (`ecv_iter`) and moves the shares to those of the pair
    (`share_tendsto`). Continuity is asked only at that point, and only
    within the share vectors of profiles.
  * `prop5`, `prop5_tie` (Proposition 5): at a profile with a pair of
    clones, independence of clones gives every other candidate its
    probability at the profile without them and the clones together the
    probability of x; for a rule that breaks ties of a base rule, a tie
    created by cloning at a profile that is not a tie can only divide the
    share of the clones.
  * The example of Section 4 (`mlRV_not_indepClones`): maximal lotteries
    (`IsMaxLot`, πᵀG ≥ 0, with the margins `margZ`), ties broken by a random
    voter choosing among all alternatives (`mlRV`). Four voters a b, two b a
    elect a with certainty (`unique_pEx`); with a cloned into a, a′ and three
    voters preferring each to the other, the maximal lotteries are exactly
    the lotteries on a and a′ (`maxLot_pEx'_iff`), and the random voter gives
    b one third (`mlRV_pEx`).

  Not here: Propositions 6 to 20, which are in the later files on
  *Equality of Voters and Alternatives* listed in `README.md`.
-/

module

public import Mathlib

@[expose] public section

namespace EqualityVA

open Finset

/-! ### Ballots, profiles, rules -/

/-- A strict ranking of the candidates `Fin m`, best first. -/
def ValidB {m : ℕ} (b : List (Fin m)) : Prop := b.Nodup ∧ b.length = m

instance {m : ℕ} (b : List (Fin m)) : Decidable (ValidB b) := by
  unfold ValidB; infer_instance

/-- A profile of strict rankings. -/
def ValidP {m : ℕ} (p : Multiset (List (Fin m))) : Prop := ∀ b ∈ p, ValidB b

/-- A ballot together with its reverse. -/
def pair {m : ℕ} (b : List (Fin m)) : Multiset (List (Fin m)) := ↑[b, b.reverse]

/-- A rule for `m` candidates. -/
abbrev Rule (m : ℕ) := Multiset (List (Fin m)) → Fin m → ℝ

/-- The numbers sum to one at every strict profile. -/
def Lottery {m : ℕ} (L : Rule m) : Prop := ∀ p, ValidP p → ∑ x, L p x = 1

/-- Equality of voters (the Equality Criterion). -/
def ECV {m : ℕ} (L : Rule m) : Prop :=
  ∀ p b, ValidP p → ValidB b → L (p + pair b) = L p

/-- Neutrality: renaming the candidates renames the lottery. -/
def Neutral {m : ℕ} (L : Rule m) : Prop :=
  ∀ (τ : Equiv.Perm (Fin m)) p, ValidP p → ∀ x, L (p.map (List.map τ)) (τ x) = L p x

/-- A sum of pairs of a strict ranking and its reverse. -/
def Balanced {m : ℕ} (p : Multiset (List (Fin m))) : Prop :=
  ∃ bs : List (List (Fin m)), (∀ b ∈ bs, ValidB b) ∧ p = (bs.map pair).sum

/-! ### Clones -/

/-- Merge the new candidate `Fin.last m` into `x`. -/
def merge {m : ℕ} (x : Fin m) (y : Fin (m + 1)) : Fin m :=
  if h : (y : ℕ) < m then ⟨y, h⟩ else x

/-- The ballot with the two clones merged into `x`: the new candidate is
    removed, and the others keep their names. -/
def unclone {m : ℕ} (x : Fin m) (b : List (Fin (m + 1))) : List (Fin m) :=
  (b.filter (fun y => y ≠ Fin.last m)).map (merge x)

/-- `x` and the new candidate `Fin.last m` are adjacent in the ballot. -/
def IsClone {m : ℕ} (x : Fin m) (b : List (Fin (m + 1))) : Prop :=
  ∃ l₁ l₂, b = l₁ ++ Fin.castSucc x :: Fin.last m :: l₂ ∨ b = l₁ ++ Fin.last m :: Fin.castSucc x :: l₂

/-- Equality of voters holds from `p` on: adding a balanced profile never
    changes the lottery. Otherwise `p` is a tie. -/
def Settled {m : ℕ} (L : Rule m) (p : Multiset (List (Fin m))) : Prop :=
  ∀ q, Balanced q → L (p + q) = L p

/-- Independence of clones, for a pair of clones `x` and `Fin.last m`. -/
def IndepClones (L : ∀ m, Rule m) : Prop :=
  ∀ m (x : Fin m) (p : Multiset (List (Fin (m + 1)))), ValidP p → (∀ b ∈ p, IsClone x b) →
    (∀ y : Fin m, y ≠ x → L (m + 1) p (Fin.castSucc y) = L m (p.map (unclone x)) y) ∧
    L (m + 1) p (Fin.castSucc x) + L (m + 1) p (Fin.last m) = L m (p.map (unclone x)) x

/-! ### Balanced profiles -/

variable {m : ℕ}

lemma validB_reverse {b : List (Fin m)} (h : ValidB b) : ValidB b.reverse :=
  ⟨List.nodup_reverse.mpr h.1, by rw [List.length_reverse]; exact h.2⟩

lemma validB_map (τ : Equiv.Perm (Fin m)) {b : List (Fin m)} (h : ValidB b) :
    ValidB (b.map τ) :=
  ⟨h.1.map τ.injective, by rw [List.length_map]; exact h.2⟩

lemma mem_pair {b c : List (Fin m)} : c ∈ pair b ↔ c = b ∨ c = b.reverse := by
  simp [pair]

lemma validP_add {p q : Multiset (List (Fin m))} (hp : ValidP p) (hq : ValidP q) :
    ValidP (p + q) := fun b hb => by
  rcases Multiset.mem_add.mp hb with h | h
  · exact hp b h
  · exact hq b h

lemma validP_pairs {bs : List (List (Fin m))} (h : ∀ b ∈ bs, ValidB b) :
    ValidP (bs.map pair).sum := by
  induction bs with
  | nil => intro b hb; simp at hb
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons]
    refine validP_add (fun c hc => ?_) (ih fun c hc => h c (List.mem_cons_of_mem b hc))
    rcases mem_pair.mp hc with rfl | rfl
    · exact h c (by simp)
    · exact validB_reverse (h b (by simp))

lemma validP_balanced {p : Multiset (List (Fin m))} (hp : Balanced p) : ValidP p := by
  obtain ⟨bs, hbs, rfl⟩ := hp
  exact validP_pairs hbs

/-- Adding pairs one at a time. -/
lemma add_pairs {L : Rule m} (hL : ECV L) {p : Multiset (List (Fin m))} (hp : ValidP p) :
    ∀ {bs : List (List (Fin m))}, (∀ b ∈ bs, ValidB b) → L (p + (bs.map pair).sum) = L p
  | [], _ => by simp
  | b :: bs, h => by
    have hbs : ∀ c ∈ bs, ValidB c := fun c hc => h c (List.mem_cons_of_mem b hc)
    rw [List.map_cons, List.sum_cons, add_left_comm, add_comm]
    rw [hL _ b (validP_add hp (validP_pairs hbs)) (h b (by simp))]
    exact add_pairs hL hp hbs

/-- All balanced profiles have the same lottery. -/
theorem balanced_eq {L : Rule m} (hL : ECV L) {p q : Multiset (List (Fin m))}
    (hp : Balanced p) (hq : Balanced q) : L p = L q := by
  obtain ⟨bs, hbs, rfl⟩ := hp
  obtain ⟨cs, hcs, rfl⟩ := hq
  rw [← add_pairs hL (validP_pairs hbs) hcs, ← add_pairs hL (validP_pairs hcs) hbs, add_comm]

lemma map_pairs (τ : Equiv.Perm (Fin m)) (bs : List (List (Fin m))) :
    (bs.map pair).sum.map (List.map τ) = ((bs.map (List.map τ)).map pair).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, Multiset.map_add, ih, List.map_cons, List.map_cons,
      List.sum_cons]
    congr 1
    simp [pair]

lemma balanced_map (τ : Equiv.Perm (Fin m)) {p : Multiset (List (Fin m))} (hp : Balanced p) :
    Balanced (p.map (List.map τ)) := by
  obtain ⟨bs, hbs, rfl⟩ := hp
  refine ⟨bs.map (List.map τ), fun c hc => ?_, map_pairs τ bs⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact validB_map τ (hbs b hb)

/-- A lottery fixed by every renaming is uniform. -/
lemma uniform_of_fixed {L : Rule m} (hlot : Lottery L) {p : Multiset (List (Fin m))}
    (hv : ValidP p) (hfix : ∀ (τ : Equiv.Perm (Fin m)) y, L p (τ y) = L p y) (x : Fin m) :
    L p x = 1 / m := by
  have hconst : ∀ y, L p y = L p x := fun y => by
    have := hfix (Equiv.swap x y) x
    rwa [Equiv.swap_apply_left] at this
  have hsum := hlot p hv
  rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  rw [eq_div_iff hm, mul_comm]
  exact hsum

/-- **Proposition 1.** A neutral lottery rule satisfying EC-V gives the uniform
    lottery at every balanced profile. -/
theorem prop1 {L : Rule m} (hlot : Lottery L) (hn : Neutral L) (hL : ECV L)
    {p : Multiset (List (Fin m))} (hp : Balanced p) (x : Fin m) : L p x = 1 / m := by
  have hv := validP_balanced hp
  refine uniform_of_fixed hlot hv (fun τ y => ?_) x
  have h := hn τ p hv y
  rwa [balanced_eq hL (balanced_map τ hp) hp] at h

/-! ### Proposition 2 -/

/-- {ab, ba} on two candidates. -/
def p₂ : Multiset (List (Fin 2)) := pair [0, 1]

/-- {a a′ b, b a′ a} on three candidates, a = 0, b = 1, a′ = 2 = `Fin.last 2`. -/
def p₃ : Multiset (List (Fin 3)) := pair [0, 2, 1]

lemma balanced_p₂ : Balanced p₂ := ⟨[[0, 1]], by decide, by simp [p₂]⟩

lemma balanced_p₃ : Balanced p₃ := ⟨[[0, 2, 1]], by decide, by simp [p₃]⟩

lemma clone_p₃ : ∀ b ∈ p₃, IsClone (0 : Fin 2) b := by
  intro b hb
  rw [p₃, mem_pair] at hb
  rcases hb with rfl | rfl
  · exact ⟨[], [1], Or.inl (by decide)⟩
  · exact ⟨[1], [], Or.inr (by decide)⟩

lemma unclone_p₃ : p₃.map (unclone (0 : Fin 2)) = p₂ := by decide

/-- **Proposition 2, with two and three candidates.** -/
theorem prop2_sizes (L₂ : Rule 2) (L₃ : Rule 3) (hlot₂ : Lottery L₂) (hlot₃ : Lottery L₃)
    (hn₂ : Neutral L₂) (hn₃ : Neutral L₃) (hL₂ : ECV L₂) (hL₃ : ECV L₃)
    (hc : L₃ p₃ (Fin.castSucc 0) + L₃ p₃ (Fin.last 2) = L₂ (p₃.map (unclone 0)) 0) : False := by
  rw [unclone_p₃, prop1 hlot₂ hn₂ hL₂ balanced_p₂, prop1 hlot₃ hn₃ hL₃ balanced_p₃,
    prop1 hlot₃ hn₃ hL₃ balanced_p₃] at hc
  norm_num at hc

/-- **Proposition 2.** No neutral lottery rule, defined for every number of
    candidates, satisfies EC-V and independence of clones. -/
theorem prop2 (L : ∀ m, Rule m) (hlot : ∀ m, 0 < m → Lottery (L m)) (hn : ∀ m, Neutral (L m))
    (hL : ∀ m, ECV (L m)) (hic : IndepClones L) : False :=
  prop2_sizes (L 2) (L 3) (hlot 2 (by norm_num)) (hlot 3 (by norm_num)) (hn 2) (hn 3) (hL 2) (hL 3)
    (hic 2 0 p₃ (validP_balanced balanced_p₃) clone_p₃).2

/-! ### Proposition 3 -/

/-- The vote shares of a profile: the share of every ballot. -/
noncomputable def share (p : Multiset (List (Fin m))) : List (Fin m) → ℝ :=
  fun c => (p.count c : ℝ) / (Multiset.card p : ℝ)

lemma validP_pair {b : List (Fin m)} (hb : ValidB b) : ValidP (pair b) := fun c hc => by
  rcases mem_pair.mp hc with rfl | rfl
  · exact hb
  · exact validB_reverse hb

lemma ecv_iter {L : Rule m} (hL : ECV L) {p : Multiset (List (Fin m))} (hp : ValidP p)
    {b : List (Fin m)} (hb : ValidB b) : ∀ k : ℕ, L (p + k • pair b) = L p
  | 0 => by simp
  | k + 1 => by
    rw [succ_nsmul, ← add_assoc,
      hL _ _ (validP_add hp fun c hc => validP_pair hb c (Multiset.mem_nsmul.mp hc).2) hb]
    exact ecv_iter hL hp hb k

/-- Adding k pairs {b, b̃}, the shares tend to those of the pair. -/
lemma share_tendsto {p : Multiset (List (Fin m))} (hp0 : p ≠ 0) (b : List (Fin m)) :
    Filter.Tendsto (fun k : ℕ => share (p + k • pair b)) Filter.atTop (nhds (share (pair b))) := by
  rw [tendsto_pi_nhds]
  intro c
  have hcard : Multiset.card (pair b) = 2 := rfl
  have hN : (0 : ℝ) < (Multiset.card p : ℝ) := by
    exact_mod_cast Multiset.card_pos.mpr hp0
  have e : ∀ k : ℕ, share (p + k • pair b) c =
      ((pair b).count c : ℝ) / 2 + ((p.count c : ℝ) - (Multiset.card p : ℝ) *
        ((pair b).count c : ℝ) / 2) / ((Multiset.card p : ℝ) + 2 * k) := by
    intro k
    simp only [share, Multiset.count_add, Multiset.count_nsmul, Multiset.card_add,
      Multiset.card_nsmul, hcard]
    have hpos : (0 : ℝ) < (Multiset.card p : ℝ) + 2 * k := by positivity
    push_cast
    field_simp
    ring
  have hval : share (pair b) c = ((pair b).count c : ℝ) / 2 := by
    simp only [share, hcard]; push_cast; rfl
  simp only [e, hval]
  conv => rhs; rw [← add_zero (((pair b).count c : ℝ) / 2)]
  refine tendsto_const_nhds.add (Filter.Tendsto.div_atTop tendsto_const_nhds ?_)
  refine Filter.tendsto_atTop_add_const_left _ _ ?_
  exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop

/-- **Proposition 3.** A rule that depends only on the vote shares
    (`L p = F (share p)` at every nonempty profile), satisfies EC-V and is
    continuous in the shares at those of one pair {b, b̃} (within the share
    vectors of profiles) gives every nonempty strict profile the lottery of
    that pair: it is constant. -/
theorem prop3 {L : Rule m} (F : (List (Fin m) → ℝ) → Fin m → ℝ)
    (hF : ∀ p, ValidP p → p ≠ 0 → L p = F (share p)) (hL : ECV L) {b : List (Fin m)}
    (hb : ValidB b) (hc : ContinuousWithinAt F (Set.range share) (share (pair b))) {p : Multiset (List (Fin m))}
    (hp : ValidP p) (hp0 : p ≠ 0) : L p = L (pair b) := by
  have hvalid : ∀ k : ℕ, ValidP (p + k • pair b) := fun k =>
    validP_add hp fun c hc => validP_pair hb c (Multiset.mem_nsmul.mp hc).2
  have hne : ∀ k : ℕ, p + k • pair b ≠ 0 := fun k h => hp0 (by
    have := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.mp (by omega))
  have hconst : ∀ k : ℕ, F (share (p + k • pair b)) = L p := fun k => by
    rw [← hF _ (hvalid k) (hne k), ecv_iter hL hp hb k]
  have hlim := hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨share_tendsto hp0 b, Filter.Eventually.of_forall fun k => ⟨_, rfl⟩⟩)
  have : F (share (pair b)) = L p :=
    tendsto_nhds_unique hlim (by simp only [Function.comp_def, hconst]; exact tendsto_const_nhds)
  rw [← this, hF _ (validP_pair hb) (by simp [pair])]

/-- **Proposition 3, constant.** Under the same hypotheses, all nonempty
    strict profiles have one lottery. -/
theorem prop3_const {L : Rule m} (F : (List (Fin m) → ℝ) → Fin m → ℝ)
    (hF : ∀ p, ValidP p → p ≠ 0 → L p = F (share p)) (hL : ECV L) {b : List (Fin m)}
    (hb : ValidB b) (hc : ContinuousWithinAt F (Set.range share) (share (pair b))) {p q : Multiset (List (Fin m))}
    (hp : ValidP p) (hp0 : p ≠ 0) (hq : ValidP q) (hq0 : q ≠ 0) : L p = L q := by
  rw [prop3 F hF hL hb hc hp hp0, prop3 F hF hL hb hc hq hq0]

/-! ### Proposition 4 -/

lemma balanced_pair {b : List (Fin m)} (hb : ValidB b) : Balanced (pair b) :=
  ⟨[b], fun c hc => by rw [List.mem_singleton.mp hc]; exact hb, by simp⟩

lemma pair_map (τ : Equiv.Perm (Fin m)) (b : List (Fin m)) :
    (pair b).map (List.map τ) = pair (b.map τ) := by
  simp [pair]

lemma finRange_valid (n : ℕ) : ValidB (List.finRange n) := ⟨List.nodup_finRange n, by simp⟩

/-- From a settled balanced profile, the lottery is fixed by every renaming. -/
lemma settled_fixed {L : Rule m} (hn : Neutral L) {P : Multiset (List (Fin m))}
    (hP : Balanced P) (hs : Settled L P) (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    L P (σ x) = L P x := by
  have hv := validP_balanced hP
  have h1 : L (P + P.map (List.map σ)) = L P := hs _ (balanced_map σ hP)
  have h2 : L (P + P.map (List.map σ.symm)) = L P := hs _ (balanced_map σ.symm hP)
  have e : (P + P.map (List.map σ.symm)).map (List.map σ) = P.map (List.map σ) + P := by
    rw [Multiset.map_add]
    congr 1
    simp [Multiset.map_map, Function.comp_def]
  have h3 := hn σ (P + P.map (List.map σ.symm))
    (validP_add hv (validP_balanced (balanced_map σ.symm hP))) x
  rw [e, add_comm, h1, h2] at h3
  exact h3

/-- Any two strict rankings differ by a renaming. -/
lemma exists_perm {n : ℕ} {b t : List (Fin n)} (hb : ValidB b) (ht : ValidB t) :
    ∃ τ : Equiv.Perm (Fin n), b.map τ = t := by
  have ib : Function.Injective (fun i : Fin n => b[i.val]'(by rw [hb.2]; exact i.isLt)) :=
    fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hb.1).mp h)
  have it : Function.Injective (fun i : Fin n => t[i.val]'(by rw [ht.2]; exact i.isLt)) :=
    fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff ht.1).mp h)
  let eb := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ib)
  let et := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp it)
  refine ⟨eb.symm.trans et, List.ext_getElem (by rw [List.length_map, hb.2, ht.2]) fun i h₁ h₂ => ?_⟩
  have hi : i < n := by rw [List.length_map, hb.2] at h₁; exact h₁
  rw [List.getElem_map]
  have e : b[i]'(by rw [hb.2]; exact hi) = eb ⟨i, hi⟩ := rfl
  rw [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

lemma merge_castSucc (x y : Fin m) : merge x (Fin.castSucc y) = y := by
  simp [merge]

lemma unclone_reverse (x : Fin m) (b : List (Fin (m + 1))) :
    unclone x b.reverse = (unclone x b).reverse := by
  simp [unclone]

/-- The ranking a a′ c₁ … with the clones a = 0 and a′ = `Fin.last` on top. -/
def tgtRest (k : ℕ) : List (Fin (k + 1 + 1)) :=
  (List.finRange k).map (fun i => Fin.castSucc i.succ)

def tgt (k : ℕ) : List (Fin (k + 1 + 1)) := Fin.castSucc 0 :: Fin.last (k + 1) :: tgtRest k

lemma tgt_valid (k : ℕ) : ValidB (tgt k) := by
  refine ⟨?_, by simp [tgt, tgtRest]⟩
  have hR : (tgtRest k).Nodup :=
    (List.nodup_finRange k).map (fun i j h => Fin.succ_inj.mp (Fin.castSucc_inj.mp h))
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hR⟩⟩
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact (Fin.castSucc_lt_last _).ne h
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i (Fin.castSucc_inj.mp hi)
  · intro h
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact (Fin.castSucc_lt_last _).ne hi

lemma clone_tgt (k : ℕ) : ∀ c ∈ pair (tgt k), IsClone (0 : Fin (k + 1)) c := by
  intro c hc
  rcases mem_pair.mp hc with rfl | rfl
  · exact ⟨[], tgtRest k, Or.inl rfl⟩
  · exact ⟨(tgtRest k).reverse, [], Or.inr (by simp [tgt])⟩

lemma unclone_tgt (k : ℕ) : unclone 0 (tgt k) = List.finRange (k + 1) := by
  have hR : (tgtRest k).filter (fun y => y ≠ Fin.last (k + 1)) = tgtRest k :=
    List.filter_eq_self.mpr fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      simp [(Fin.castSucc_lt_last _).ne]
  unfold unclone tgt
  simp only [List.filter_cons, hR]
  rw [List.finRange_succ]
  simp [tgtRest, Function.comp_def]
  refine ⟨Fin.ext (by simp [merge]), fun a => Fin.ext (by simp [merge])⟩

lemma unclone_pair_tgt (k : ℕ) :
    (pair (tgt k)).map (unclone 0) = pair (List.finRange (k + 1)) := by
  rw [pair, Multiset.map_coe, List.map_cons, List.map_cons, List.map_nil, unclone_reverse,
    unclone_tgt]
  rfl

lemma map_rev_finRange (n : ℕ) : (List.finRange n).map Fin.rev = (List.finRange n).reverse := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_map, List.length_reverse, List.length_finRange] at h₁ h₂
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange]
  ext
  simp [Fin.val_rev]
  omega

lemma map_rev_finRange_reverse (n : ℕ) :
    (List.finRange n).reverse.map Fin.rev = List.finRange n := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_map, List.length_reverse, List.length_finRange] at h₁ h₂
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange]
  ext
  simp [Fin.val_rev]
  omega

/-- Reversing the names fixes {b, b̃} for b = 0 1 … n−1. -/
lemma pair_rev_fixed (n : ℕ) :
    (pair (List.finRange n)).map (List.map ⇑(Fin.revPerm : Equiv.Perm (Fin n))) =
      pair (List.finRange n) := by
  have hf : (⇑(Fin.revPerm : Equiv.Perm (Fin n))) = Fin.rev := funext fun i => Fin.revPerm_apply i
  rw [hf, pair, Multiset.map_coe, List.map_cons, List.map_cons, List.map_nil, map_rev_finRange,
    map_rev_finRange_reverse]
  exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)

/-- **Proposition 4.** For a neutral lottery rule independent of clones, with
    three or more candidates, every profile of a ballot and its reverse is a
    tie: some balanced profile changes its lottery. -/
theorem prop4 (L : ∀ m, Rule m) (hlot : ∀ m, 0 < m → Lottery (L m)) (hn : ∀ m, Neutral (L m))
    (hic : IndepClones L) {k : ℕ} (hk : 1 ≤ k) {b : List (Fin (k + 1 + 1))} (hb : ValidB b) :
    ¬ Settled (L (k + 1 + 1)) (pair b) := by
  intro hs
  have hP := balanced_pair hb
  -- the lottery at {b, b̃} is uniform
  have hu : ∀ y, L (k + 1 + 1) (pair b) y = 1 / ((k + 1 + 1 : ℕ) : ℝ) :=
    uniform_of_fixed (hlot _ (by omega)) (validP_balanced hP) (settled_fixed (hn _) hP hs)
  -- rename b so that its top two are the clones 0 and `Fin.last`
  obtain ⟨τ, hτ⟩ := exists_perm hb (tgt_valid k)
  have hP' : (pair b).map (List.map τ) = pair (tgt k) := by rw [pair_map, hτ]
  have hu' : ∀ z, L (k + 1 + 1) (pair (tgt k)) z = 1 / ((k + 1 + 1 : ℕ) : ℝ) := fun z => by
    have := hn _ τ (pair b) (validP_balanced hP) (τ.symm z)
    rw [hP', Equiv.apply_symm_apply, hu] at this
    exact this
  -- merge the clones
  obtain ⟨hother, hgroup⟩ :=
    hic (k + 1) 0 (pair (tgt k)) (validP_balanced (balanced_pair (tgt_valid k))) (clone_tgt k)
  rw [unclone_pair_tgt, hu', hu'] at hgroup
  have h0 : Fin.rev (0 : Fin (k + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hy := hother (Fin.rev 0) h0
  rw [unclone_pair_tgt, hu'] at hy
  -- reversing the names fixes the merged profile and exchanges top and bottom
  have hρ := hn (k + 1) Fin.revPerm (pair (List.finRange (k + 1)))
    (validP_balanced (balanced_pair (finRange_valid _))) 0
  rw [pair_rev_fixed, Fin.revPerm_apply] at hρ
  rw [hρ, ← hgroup] at hy
  have hpos : (0 : ℝ) < 1 / ((k + 1 + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- **Proposition 2, from m − 1 to m candidates**, for every m − 1 ≥ 2: at
    the balanced profile {b, b̃} whose top two are clones, EC-V gives the
    cloned group 2/m, while independence of clones asks for the 1/(m − 1)
    of the merged candidate. -/
theorem prop2_count (L : ∀ m, Rule m) (hlot : ∀ m, 0 < m → Lottery (L m)) (hn : ∀ m, Neutral (L m))
    (hL : ∀ m, ECV (L m)) (hic : IndepClones L) {k : ℕ} (hk : 1 ≤ k) : False := by
  have hP := balanced_pair (tgt_valid k)
  obtain ⟨-, hgroup⟩ := hic (k + 1) 0 (pair (tgt k)) (validP_balanced hP) (clone_tgt k)
  rw [unclone_pair_tgt, prop1 (hlot _ (by omega)) (hn _) (hL _) hP,
    prop1 (hlot _ (by omega)) (hn _) (hL _) hP,
    prop1 (hlot _ (by omega)) (hn _) (hL _) (balanced_pair (finRange_valid _))] at hgroup
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hgroup
  field_simp at hgroup
  linarith

/-! ### Proposition 5 -/

/-- **Proposition 5, first part.** At a profile with a pair of clones, every
    other candidate keeps its probability, and the clones together get the
    probability of x. -/
theorem prop5 (L : ∀ m, Rule m) (hic : IndepClones L) {m : ℕ} (x : Fin m)
    (p : Multiset (List (Fin (m + 1)))) (hp : ValidP p) (hcl : ∀ b ∈ p, IsClone x b) :
    (∀ y : Fin m, y ≠ x → L (m + 1) p (Fin.castSucc y) = L m (p.map (unclone x)) y) ∧
    L (m + 1) p (Fin.castSucc x) + L (m + 1) p (Fin.last m) = L m (p.map (unclone x)) x :=
  hic m x p hp hcl

/-- **Proposition 5, second part.** A rule that follows a base rule B away
    from its ties and a tie-breaker TB at them: if the profile without the
    clones is not a tie and the one with them is, the tie-breaker gives every
    other candidate its probability under B and the clones together the
    probability of x. It can only divide the share of the clones. -/
theorem prop5_tie (B TB : ∀ m, Rule m) (Tie : ∀ m, Multiset (List (Fin m)) → Prop)
    [∀ m, DecidablePred (Tie m)]
    (hic : IndepClones fun m p => if Tie m p then TB m p else B m p) {m : ℕ} (x : Fin m)
    (p : Multiset (List (Fin (m + 1)))) (hp : ValidP p) (hcl : ∀ b ∈ p, IsClone x b)
    (h0 : ¬ Tie m (p.map (unclone x))) (h1 : Tie (m + 1) p) :
    (∀ y : Fin m, y ≠ x → TB (m + 1) p (Fin.castSucc y) = B m (p.map (unclone x)) y) ∧
    TB (m + 1) p (Fin.castSucc x) + TB (m + 1) p (Fin.last m) = B m (p.map (unclone x)) x := by
  have := hic m x p hp hcl
  simp only [h1, h0, ite_true, ite_false] at this
  exact this

/-! ### The example of Section 4: a random voter choosing among all alternatives -/

/-- x is above y on the ballot b. -/
def above (b : List (Fin m)) (x y : Fin m) : Bool := decide (List.Sublist [x, y] b)

/-- The margin of x over y. -/
def margZ (p : Multiset (List (Fin m))) (x y : Fin m) : ℤ :=
  (p.map fun b => if above b x y then (1 : ℤ) else if above b y x then -1 else 0).sum

/-- π is a maximal lottery of p: a lottery that no candidate beats in
    expectation, πᵀG ≥ 0. -/
def IsMaxLot (p : Multiset (List (Fin m))) (π : Fin m → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ ∀ y, 0 ≤ ∑ x, π x * (margZ p x y : ℝ)

/-- A random voter's first choice: the share of the ballots with x on top. -/
noncomputable def topShare (p : Multiset (List (Fin m))) (x : Fin m) : ℝ :=
  ((p.filter fun b => b.head? = some x).card : ℝ) / p.card

/-- Maximal lotteries, and where there is more than one, a random voter
    choosing among all alternatives. -/
noncomputable def mlRV : ∀ m, Rule m := fun _ p => by
  classical exact if h : ∃! π, IsMaxLot p π then Classical.choose h.exists else topShare p

/-- Four voters rank a above b and two b above a; a = 0, b = 1. -/
def pEx : Multiset (List (Fin 2)) :=
  ↑([[0, 1], [0, 1], [0, 1], [0, 1], [1, 0], [1, 0]] : List (List (Fin 2)))

/-- a replaced by a and a′ = 2 = `Fin.last 2`, three voters preferring each to
    the other. -/
def pEx' : Multiset (List (Fin 3)) :=
  ↑([[0, 2, 1], [0, 2, 1], [2, 0, 1], [2, 0, 1], [1, 0, 2], [1, 2, 0]] : List (List (Fin 3)))

lemma valid_pEx' : ValidP pEx' := by
  intro b hb
  simp only [pEx', Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma clone_pEx' : ∀ b ∈ pEx', IsClone (0 : Fin 2) b := by
  intro b hb
  simp only [pEx', Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], [1], Or.inl (by decide)⟩
  · exact ⟨[], [1], Or.inl (by decide)⟩
  · exact ⟨[], [1], Or.inr (by decide)⟩
  · exact ⟨[], [1], Or.inr (by decide)⟩
  · exact ⟨[1], [], Or.inl (by decide)⟩
  · exact ⟨[1], [], Or.inr (by decide)⟩

lemma unclone_pEx' : pEx'.map (unclone (0 : Fin 2)) = pEx := by decide

/-- At pEx the maximal lottery is unique: a with certainty. -/
lemma maxLot_pEx {π : Fin 2 → ℝ} (h : IsMaxLot pEx π) : π 1 = 0 := by
  obtain ⟨hnn, -, hG⟩ := h
  have h10 : margZ pEx 1 0 = -2 := by decide
  have h00 : margZ pEx 0 0 = 0 := by decide
  have := hG 0
  rw [Fin.sum_univ_two, h10, h00] at this
  push_cast at this
  linarith [hnn 1]

lemma unique_pEx : ∃! π, IsMaxLot pEx π := by
  refine ⟨![1, 0], ⟨fun x => by fin_cases x <;> simp, by simp [Fin.sum_univ_two], fun y => ?_⟩,
    fun π hπ => ?_⟩
  · have h01 : margZ pEx 0 1 = 2 := by decide
    have h00 : margZ pEx 0 0 = 0 := by decide
    fin_cases y <;> simp [Fin.sum_univ_two, h01, h00]
  · have h1 := maxLot_pEx hπ
    have hs := hπ.2.1
    rw [Fin.sum_univ_two, h1] at hs
    funext x
    fin_cases x <;> simp [h1]
    linarith

/-- **The maximal lotteries at the profile with clones** are exactly the
    lotteries on a and a′. -/
lemma maxLot_pEx'_iff (π : Fin 3 → ℝ) :
    IsMaxLot pEx' π ↔ (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ π 1 = 0 := by
  have g : ∀ x y, margZ pEx' x y = ![![0, 2, 0], ![-2, 0, -2], ![0, 2, 0]] x y := by decide
  simp only [IsMaxLot, g, Fin.sum_univ_three]
  constructor
  · rintro ⟨hnn, hs, hG⟩
    refine ⟨hnn, hs, ?_⟩
    have := hG 0
    simp at this
    linarith [hnn 1]
  · rintro ⟨hnn, hs, h1⟩
    refine ⟨hnn, hs, fun y => ?_⟩
    fin_cases y <;> simp [h1]
    linarith [hnn 0, hnn 2]

lemma not_unique_pEx' : ¬ ∃! π, IsMaxLot pEx' π := by
  rintro ⟨π, -, huniq⟩
  have ha := huniq ![1, 0, 0] ((maxLot_pEx'_iff _).mpr
    ⟨fun x => by fin_cases x <;> simp, by simp [Fin.sum_univ_three], by simp⟩)
  have ha' := huniq ![0, 0, 1] ((maxLot_pEx'_iff _).mpr
    ⟨fun x => by fin_cases x <;> simp, by simp [Fin.sum_univ_three], by simp⟩)
  have := congr_fun (ha.trans ha'.symm) 0
  simp at this

/-- **The example.** At pEx the rule elects a with certainty; at pEx′, with a
    cloned, the maximal lottery is not unique and the random voter gives b a
    third. So maximal lotteries with this tie-breaker are not independent of
    clones. -/
theorem mlRV_pEx : mlRV 2 pEx 1 = 0 ∧ mlRV 3 pEx' 1 = 1 / 3 := by
  constructor
  · simp only [mlRV, dite_eq_left unique_pEx]
    exact maxLot_pEx (Classical.choose_spec unique_pEx.exists)
  · simp only [mlRV, dite_eq_right not_unique_pEx', topShare]
    have h1 : (pEx'.filter fun b => b.head? = some (1 : Fin 3)).card = 2 := by decide
    have h2 : Multiset.card pEx' = 6 := by decide
    rw [h1, h2]
    norm_num

theorem mlRV_not_indepClones : ¬ IndepClones mlRV := by
  intro hic
  have h := (hic 2 0 pEx' valid_pEx' clone_pEx').1 1 (by decide)
  rw [unclone_pEx'] at h
  have e : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
  rw [e, mlRV_pEx.1, mlRV_pEx.2] at h
  norm_num at h

end EqualityVA
