/-
  Step 3 (c) of Appendix A of *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 8 and Appendix
  A): the order drawn along the tree of clone sets, and with it condition
  1′ of Proposition 11 for the rule as the note defines it.

  Setting. A tree (`Tr`) has candidates as leaves; a node either puts its
  children in a uniformly random order (`Kind.perm`, the first and third
  kinds of the note) or in one of the two directions of a line
  (`Kind.line`), and then the same inside each child. `dist t` is the
  resulting distribution of orders, as a list of weights with orders, and
  `E` the expectation under it (`mass_dist`: the weights add up to one;
  `supp_dist`: every order is a permutation of the leaves; `E_two`: a node
  with two children draws alike whatever its kind).
  * `xp`: the tree of p′ from the tree of p, as Step 3 (c) describes it: the
    leaf x becomes the subtree `blk` on the clones if X is a node of the
    tree of p′, and as a child of a line it becomes a run R of children of
    that line if X is a run of neighbours there (if X is a node, R is
    `[blk]`). Everything else stays, kinds included.
  * `rel_xp`: the orders drawn along the tree of p′ correspond to those
    drawn along the tree of p, with the same weights (`Rel`, `Corr`): the
    clones are consecutive, in the place of x, and in an order that is a
    permutation of X. Both directions of a line keep the run consecutive.
  * `order_step`: one draw of the order, by Step 4: the lottery that the
    order of p′ leaves, merged, is the one the order of p leaves.
  * `ruleT`, `clones_ruleT`, `prop11_clones_tree`: the rule of Proposition
    11 (voters drawn in turn, then the order drawn along the tree), and
    condition 1′ for it, for maximal lotteries with margins as in
    `ClonesMaximal.CloneMargins` and the ballots of p′ of the form of Step
    1 (`Narrowing.Form`).

  What is taken as hypotheses here: that the trees of p and p′ are related by
  `xp`, or, in `clones_ruleR`, that the orders drawn along them correspond.
  `CloneTree.lean` proves the latter for the trees of clone sets of a profile,
  and `CloneTreeRules.lean` states the propositions without the hypothesis. In the note this is the structural part of Step 3 (b) and (c): the
  decomposition tree of a family of sets closed as in Step 3 (a) (Chein,
  Habib and Maurer 1981, with the clause that a clone set that is not a
  node is a union of children of a node of the second or third kind), the
  exclusion of the third kind by `CloneSets.third_kind`, and the
  correspondence of clone sets of (b) (`CloneSets.replace`,
  `CloneSets.preimage_image`). The decomposition tree is defined in
  `CloneTree.lean` (`CloneTree.Dec`) and not here. Likewise, as in `NarrowingRule.lean`, the margins enter with
  `CloneMargins` and the ballots with `Form`.
-/

module

public import Mathlib
public import Symmetry.NarrowingRule

@[expose] public section

namespace CloneOrder

/-! ### Trees and the orders drawn along them -/

/-- The kind of a node: its children are put in a uniformly random order
    (`perm`, for the first and third kinds), or in one of the two directions
    of a line (`line`). -/
inductive Kind | perm | line

/-- A tree with leaves in α. -/
inductive Tr (α : Type*) | leaf (a : α) | node (k : Kind) (cs : List (Tr α))

variable {α : Type*}

/-- A finite distribution of orders: weights with orders. -/
abbrev Dist (α : Type*) := List (ℝ × List α)

/-- Two independent orders, one after the other. -/
noncomputable def prod (d e : Dist α) : Dist α :=
  d.flatMap fun p => e.map fun q => (p.1 * q.1, p.2 ++ q.2)

/-- Independent orders one after the other. -/
noncomputable def seqD : List (Dist α) → Dist α
  | [] => [(1, [])]
  | d :: ds => prod d (seqD ds)

noncomputable def scale (c : ℝ) (d : Dist α) : Dist α := d.map fun p => (c * p.1, p.2)

/-- The children in a uniformly random order. -/
noncomputable def permD (ds : List (Dist α)) : Dist α :=
  ds.permutations.flatMap fun l => scale ((ds.length.factorial : ℝ)⁻¹) (seqD l)

/-- The children in one of the two directions of the line. -/
noncomputable def lineD (ds : List (Dist α)) : Dist α :=
  scale (1 / 2) (seqD ds) ++ scale (1 / 2) (seqD ds.reverse)

mutual
/-- **The order drawn along a tree**: at every node the children are put in
    a uniformly random order, or for a line in one of its two directions,
    and then the same inside each child. -/
noncomputable def dist : Tr α → Dist α
  | .leaf a => [(1, [a])]
  | .node .perm cs => permD (distL cs)
  | .node .line cs => lineD (distL cs)
noncomputable def distL : List (Tr α) → List (Dist α)
  | [] => []
  | c :: cs => dist c :: distL cs
end

mutual
/-- The leaves of a tree, from left to right. -/
def leaves : Tr α → List α
  | .leaf a => [a]
  | .node _ cs => leavesL cs
def leavesL : List (Tr α) → List α
  | [] => []
  | c :: cs => leaves c ++ leavesL cs
end

lemma distL_eq : ∀ cs : List (Tr α), distL cs = cs.map dist
  | [] => rfl
  | c :: cs => by rw [distL, distL_eq cs]; rfl

lemma leavesL_eq : ∀ cs : List (Tr α), leavesL cs = cs.flatMap leaves
  | [] => rfl
  | c :: cs => by rw [leavesL, leavesL_eq cs]; rfl

lemma dist_perm (cs : List (Tr α)) : dist (.node .perm cs) = permD (cs.map dist) := by
  rw [dist, distL_eq]

lemma dist_line (cs : List (Tr α)) : dist (.node .line cs) = lineD (cs.map dist) := by
  rw [dist, distL_eq]

lemma leaves_node (k : Kind) (cs : List (Tr α)) : leaves (.node k cs) = cs.flatMap leaves := by
  rw [leaves, leavesL_eq]

mutual
/-- Induction on trees, with the hypothesis for every child. -/
theorem Tr.ind {P : Tr α → Prop} (hl : ∀ a, P (.leaf a))
    (hn : ∀ k cs, (∀ c ∈ cs, P c) → P (.node k cs)) : ∀ t, P t
  | .leaf a => hl a
  | .node k cs => hn k cs (Tr.indL hl hn cs)
theorem Tr.indL {P : Tr α → Prop} (hl : ∀ a, P (.leaf a))
    (hn : ∀ k cs, (∀ c ∈ cs, P c) → P (.node k cs)) : ∀ cs : List (Tr α), ∀ c ∈ cs, P c
  | [] => fun _ h => absurd h List.not_mem_nil
  | c :: cs => fun d hd =>
    (List.mem_cons.1 hd).elim (fun h => h ▸ Tr.ind hl hn c) (fun h => Tr.indL hl hn cs d h)
end

/-! ### Expectations -/

section Expect

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The expectation of g under a distribution of orders. -/
def E (d : Dist α) (g : List α → M) : M := (d.map fun p => p.1 • g p.2).sum

/-- The total weight. -/
def mass (d : Dist α) : ℝ := (d.map Prod.fst).sum

lemma E_nil (g : List α → M) : E [] g = 0 := rfl

lemma E_cons (p : ℝ × List α) (d : Dist α) (g : List α → M) :
    E (p :: d) g = p.1 • g p.2 + E d g := by simp [E]

lemma E_append (d e : Dist α) (g : List α → M) : E (d ++ e) g = E d g + E e g := by
  simp [E]

lemma E_flatMap {ι : Type*} (l : List ι) (f : ι → Dist α) (g : List α → M) :
    E (l.flatMap f) g = (l.map fun i => E (f i) g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, E_append, ih, List.map_cons, List.sum_cons]

lemma E_scale (c : ℝ) (d : Dist α) (g : List α → M) : E (scale c d) g = c • E d g := by
  induction d with
  | nil => simp [E, scale]
  | cons p d ih =>
    simp only [scale, List.map_cons] at ih ⊢
    rw [E_cons, E_cons, ih, smul_add, smul_smul]

lemma E_congr {d : Dist α} {g h : List α → M} (hgh : ∀ p ∈ d, g p.2 = h p.2) :
    E d g = E d h := by
  unfold E
  congr 1
  exact List.map_congr_left fun p hp => by rw [hgh p hp]

lemma E_const (d : Dist α) (c : M) : E d (fun _ => c) = mass d • c := by
  induction d with
  | nil => simp [E, mass]
  | cons p d ih =>
    rw [E_cons, ih]
    simp [mass, add_smul]

lemma E_lin {N : Type*} [AddCommGroup N] [Module ℝ N] (f : M →ₗ[ℝ] N) (d : Dist α)
    (g : List α → M) : f (E d g) = E d (fun o => f (g o)) := by
  simp [E, map_list_sum, List.map_map, Function.comp_def]

lemma E_shift (c : ℝ) (a : List α) (e : Dist α) (g : List α → M) :
    E (e.map fun q => (c * q.1, a ++ q.2)) g = c • E e (fun b => g (a ++ b)) := by
  induction e with
  | nil => simp [E]
  | cons q e ih => rw [List.map_cons, E_cons, ih, E_cons, smul_add, smul_smul]

lemma E_prod (d e : Dist α) (g : List α → M) :
    E (prod d e) g = E d (fun a => E e (fun b => g (a ++ b))) := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    rw [prod, List.flatMap_cons, E_append, ← prod, ih, E_cons, E_shift]

lemma E_seqD_cons (d : Dist α) (ds : List (Dist α)) (g : List α → M) :
    E (seqD (d :: ds)) g = E d (fun a => E (seqD ds) (fun b => g (a ++ b))) := E_prod _ _ _

lemma E_seqD_nil (g : List α → M) : E (seqD []) g = g [] := by simp [seqD, E]

lemma E_seqD_single (d : Dist α) (g : List α → M) : E (seqD [d]) g = E d g := by
  rw [E_seqD_cons]; simp [E_seqD_nil]

lemma E_seqD_append (l₁ l₂ : List (Dist α)) (g : List α → M) :
    E (seqD (l₁ ++ l₂)) g = E (seqD l₁) (fun a => E (seqD l₂) (fun b => g (a ++ b))) := by
  induction l₁ generalizing g with
  | nil => simp [E_seqD_nil]
  | cons d l ih =>
    rw [List.cons_append, E_seqD_cons, E_seqD_cons]
    congr 1; funext a
    rw [ih]
    congr 1; funext a'
    congr 1; funext b
    rw [List.append_assoc]

end Expect

/-! ### Mass and support -/

lemma mass_scale (c : ℝ) (d : Dist α) : mass (scale c d) = c * mass d := by
  simp [mass, scale, List.sum_map_mul_left, Function.comp_def]

lemma mass_append (d e : Dist α) : mass (d ++ e) = mass d + mass e := by simp [mass]

lemma mass_flatMap {ι : Type*} (l : List ι) (f : ι → Dist α) :
    mass (l.flatMap f) = (l.map fun i => mass (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, mass_append, ih, List.map_cons, List.sum_cons]

lemma mass_prod (d e : Dist α) : mass (prod d e) = mass d * mass e := by
  induction d with
  | nil => simp [prod, mass]
  | cons p d ih =>
    rw [prod, List.flatMap_cons, mass_append, ← prod, ih]
    simp [mass, List.sum_map_mul_left, Function.comp_def, add_mul]

lemma mass_seqD : ∀ ds : List (Dist α), (∀ d ∈ ds, mass d = 1) → mass (seqD ds) = 1
  | [], _ => by simp [seqD, mass]
  | d :: ds, h => by
    rw [seqD, mass_prod, h d (by simp), mass_seqD ds fun e he => h e (by simp [he]), one_mul]

lemma mass_dist : ∀ t : Tr α, mass (dist t) = 1 := by
  refine Tr.ind (fun a => by simp [dist, mass]) fun k cs ih => ?_
  have hds : ∀ d ∈ cs.map dist, mass d = 1 := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    exact ih c hc
  cases k with
  | perm =>
    rw [dist_perm, permD, mass_flatMap]
    have hl : ∀ l ∈ (cs.map dist).permutations,
        mass (scale ((((cs.map dist).length).factorial : ℝ)⁻¹) (seqD l)) =
          (((cs.map dist).length).factorial : ℝ)⁻¹ := by
      intro l hl
      rw [mass_scale, mass_seqD l fun d hd => hds d ((List.mem_permutations.1 hl).subset hd),
        mul_one]
    rw [List.map_congr_left hl, List.map_const', List.sum_replicate, List.length_permutations,
      nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  | line =>
    rw [dist_line, lineD, mass_append, mass_scale, mass_scale, mass_seqD _ hds,
      mass_seqD _ (fun d hd => hds d (List.mem_reverse.1 hd))]
    norm_num

lemma permD_map {β : Type*} (cs : List β) (f : β → Dist α) :
    permD (cs.map f) = cs.permutations.flatMap
      fun σ => scale ((cs.length.factorial : ℝ)⁻¹) (seqD (σ.map f)) := by
  rw [permD, ← List.map_permutations, List.flatMap_map, List.length_map]

/-- Every order of the distribution is a permutation of L. -/
def Supp (d : Dist α) (L : List α) : Prop := ∀ p ∈ d, p.2.Perm L

lemma supp_prod {d e : Dist α} {L₁ L₂ : List α} (h₁ : Supp d L₁) (h₂ : Supp e L₂) :
    Supp (prod d e) (L₁ ++ L₂) := by
  intro p hp
  simp only [prod, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  exact (h₁ a ha).append (h₂ b hb)

lemma supp_seqD {β : Type*} (f : β → Dist α) (L : β → List α) :
    ∀ l : List β, (∀ x ∈ l, Supp (f x) (L x)) → Supp (seqD (l.map f)) (l.flatMap L)
  | [], _ => by intro p hp; simp [seqD] at hp; simp [hp]
  | x :: l, h => by
    rw [List.map_cons, seqD, List.flatMap_cons]
    exact supp_prod (h x (by simp)) (supp_seqD f L l fun y hy => h y (by simp [hy]))

lemma supp_scale {d : Dist α} {L : List α} (h : Supp d L) (c : ℝ) : Supp (scale c d) L := by
  intro p hp
  simp only [scale, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

lemma supp_dist : ∀ t : Tr α, Supp (dist t) (leaves t) := by
  refine Tr.ind (fun a => by intro p hp; simp [dist] at hp; simp [hp, leaves]) fun k cs ih => ?_
  rw [leaves_node]
  cases k with
  | perm =>
    rw [dist_perm, permD_map]
    intro p hp
    obtain ⟨σ, hσ, hp⟩ := List.mem_flatMap.1 hp
    have hσ' := List.mem_permutations.1 hσ
    refine (supp_scale (supp_seqD dist leaves σ fun c hc => ih c (hσ'.subset hc)) _ p hp).trans
      (hσ'.flatMap_right leaves)
  | line =>
    rw [dist_line, lineD]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact supp_scale (supp_seqD dist leaves cs ih) _ p hp
    · rw [← List.map_reverse] at hp
      exact (supp_scale (supp_seqD dist leaves cs.reverse fun c hc => ih c
        (List.mem_reverse.1 hc)) _ p hp).trans ((List.reverse_perm cs).flatMap_right leaves)

/-- A node with two children draws the same orders whatever its kind, so a
    line that keeps only two children may as well be read as a node of the
    first kind. -/
lemma E_two {M : Type*} [AddCommGroup M] [Module ℝ M] (a b : Tr α) (g : List α → M) :
    E (dist (.node .perm [a, b])) g = E (dist (.node .line [a, b])) g := by
  rw [dist_perm, dist_line, permD, lineD]
  simp [List.permutations, List.permutationsAux, List.permutationsAux.rec, E_append,
    E_scale]

/-! ### Clones in the tree -/

section Clones

variable {O X : Type*}

/-- o′ is o with every x replaced by a run that is a permutation of Xs, and
    every outsider v by its copy. -/
inductive Corr (Xs : List (O ⊕ X)) : List (O ⊕ X) → List (Option O) → Prop
  | nil : Corr Xs [] []
  | out (v : O) {o' o} : Corr Xs o' o → Corr Xs (.inl v :: o') (some v :: o)
  | blk (K : List (O ⊕ X)) {o' o} : K.Perm Xs → Corr Xs o' o → Corr Xs (K ++ o') (none :: o)

lemma Corr.append {Xs : List (O ⊕ X)} {a' b' : List (O ⊕ X)} {a b : List (Option O)}
    (ha : Corr Xs a' a) (hb : Corr Xs b' b) : Corr Xs (a' ++ b') (a ++ b) := by
  induction ha with
  | nil => exact hb
  | out v _ ih => exact .out v ih
  | blk K hK _ ih => rw [List.append_assoc]; exact .blk K hK ih

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

variable (M) in
/-- d′ and d give the same expectation to every pair of functions that
    agree on corresponding orders, where the orders of d are permutations of
    L. -/
def Rel (Xs : List (O ⊕ X)) (d' : Dist (O ⊕ X)) (d : Dist (Option O)) (L : List (Option O)) :
    Prop :=
  ∀ (g' : List (O ⊕ X) → M) (g : List (Option O) → M),
    (∀ o' o, Corr Xs o' o → o.Perm L → g' o' = g o) → E d' g' = E d g

variable {Xs : List (O ⊕ X)}

lemma Rel.perm {d' : Dist (O ⊕ X)} {d : Dist (Option O)} {L L₂ : List (Option O)}
    (h : Rel M Xs d' d L) (hL : L.Perm L₂) : Rel M Xs d' d L₂ :=
  fun g' g H => h g' g fun o' o hc hp => H o' o hc (hp.trans hL)

lemma Rel.scale {d' : Dist (O ⊕ X)} {d : Dist (Option O)} {L : List (Option O)}
    (h : Rel M Xs d' d L) (c : ℝ) : Rel M Xs (CloneOrder.scale c d') (CloneOrder.scale c d) L :=
  fun g' g H => by rw [E_scale, E_scale, h g' g H]

lemma Rel.append {d₁' d₂' : Dist (O ⊕ X)} {d₁ d₂ : Dist (Option O)} {L : List (Option O)}
    (h₁ : Rel M Xs d₁' d₁ L) (h₂ : Rel M Xs d₂' d₂ L) : Rel M Xs (d₁' ++ d₂') (d₁ ++ d₂) L :=
  fun g' g H => by rw [E_append, E_append, h₁ g' g H, h₂ g' g H]

lemma rel_flatMap {ι : Type*} {f' : ι → Dist (O ⊕ X)} {f : ι → Dist (Option O)}
    {L : List (Option O)} : ∀ l : List ι, (∀ i ∈ l, Rel M Xs (f' i) (f i) L) →
      Rel M Xs (l.flatMap f') (l.flatMap f) L
  | [], _ => fun _ _ _ => rfl
  | i :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h i (by simp)).append (rel_flatMap l fun j hj => h j (by simp [hj]))

/-- Children one after the other, where the children of the tree of p′ that
    stand for one child of the tree of p (`f'`) are a list of trees. -/
lemma rel_seqD {β : Type*} (f' : β → List (Dist (O ⊕ X))) (f : β → Dist (Option O))
    (L : β → List (Option O)) :
    ∀ l : List β, (∀ x ∈ l, Rel M Xs (seqD (f' x)) (f x) (L x)) →
      Rel M Xs (seqD (l.flatMap f')) (seqD (l.map f)) (l.flatMap L)
  | [], _ => fun g' g H => by
    simp only [List.flatMap_nil, List.map_nil]
    rw [E_seqD_nil, E_seqD_nil]
    exact H [] [] .nil (List.Perm.refl _)
  | x :: l, h => fun g' g H => by
    rw [List.flatMap_cons, E_seqD_append, List.map_cons, E_seqD_cons]
    refine h x (by simp) _ _ fun a' a ha hpa => ?_
    refine rel_seqD f' f L l (fun y hy => h y (by simp [hy])) _ _ fun b' b hb hpb => ?_
    exact H _ _ (ha.append hb) (by rw [List.flatMap_cons]; exact hpa.append hpb)

/-- A set of trees whose leaves are a permutation of Xs, drawn one after
    the other, stands for x. -/
lemma rel_block {R : List (Tr (O ⊕ X))} (hR : (R.flatMap leaves).Perm Xs) :
    Rel M Xs (seqD (R.map dist)) [(1, [none])] [none] := fun g' g H => by
  have hs := supp_seqD dist leaves R fun c _ => supp_dist c
  rw [E_congr (h := fun _ => g [none]) fun p hp => H p.2 [none]
      (by simpa using Corr.blk p.2 ((hs p hp).trans hR) .nil) (List.Perm.refl _),
    E_const, mass_seqD _ fun d hd => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd; exact mass_dist c, one_smul]
  simp [E]

variable (blk : Tr (O ⊕ X)) (R : List (Tr (O ⊕ X)))

mutual
/-- **The tree of p′ from the tree of p** (Step 3 (c)): the leaf x becomes
    the tree `blk` (if X is a node of the tree of p′), except that as a
    child of a line it becomes the run R of children of the line (if X is
    a run of neighbours in a line; if X is a node, R is `[blk]`). -/
def xp : Tr (Option O) → Tr (O ⊕ X)
  | .leaf (some v) => .leaf (.inl v)
  | .leaf none => blk
  | .node .perm cs => .node .perm (xpP cs)
  | .node .line cs => .node .line (xpL cs)
def xpP : List (Tr (Option O)) → List (Tr (O ⊕ X))
  | [] => []
  | c :: cs => xp c :: xpP cs
/-- The children of a line: x becomes the run R. -/
def xpL : List (Tr (Option O)) → List (Tr (O ⊕ X))
  | [] => []
  | c :: cs => xpc c ++ xpL cs
def xpc : Tr (Option O) → List (Tr (O ⊕ X))
  | .leaf (some v) => [.leaf (.inl v)]
  | .leaf none => R
  | .node .perm cs => [.node .perm (xpP cs)]
  | .node .line cs => [.node .line (xpL cs)]
end

lemma xpP_eq : ∀ cs : List (Tr (Option O)), xpP blk R cs = cs.map (xp blk R)
  | [] => rfl
  | c :: cs => by rw [xpP, xpP_eq cs]; rfl

lemma xpL_eq : ∀ cs : List (Tr (Option O)), xpL blk R cs = cs.flatMap (xpc blk R)
  | [] => rfl
  | c :: cs => by rw [xpL, xpL_eq cs]; rfl

/-- A child of a line other than x stays a single child. -/
lemma xpc_eq (c : Tr (Option O)) : c = .leaf none ∨ xpc blk R c = [xp blk R c] := by
  rcases c with ⟨_ | v⟩ | ⟨_ | _, cs⟩
  · left; rfl
  all_goals right; rfl

lemma flatMap_single {β γ : Type*} (f : β → γ) :
    ∀ l : List β, l.flatMap (fun c => [f c]) = l.map f
  | [] => rfl
  | c :: l => by rw [List.flatMap_cons, flatMap_single f l]; rfl

lemma rel_single {d' : Dist (O ⊕ X)} {d : Dist (Option O)} {L : List (Option O)}
    (h : Rel M Xs d' d L) : Rel M Xs (seqD [d']) d L :=
  fun g' g H => by rw [E_seqD_single]; exact h g' g H

/-- The children of a line of p′, as the children of p with x replaced by
    a run `Rt` whose leaves are a permutation of Xs. -/
lemma rel_line {cs : List (Tr (Option O))} (ih : ∀ c ∈ cs, Rel M Xs (dist (xp blk R c))
    (dist c) (leaves c)) {Rt : List (Tr (O ⊕ X))} (hRt : (Rt.flatMap leaves).Perm Xs)
    (f : Tr (Option O) → List (Tr (O ⊕ X))) (hf : ∀ c ∈ cs, (c = .leaf none ∧ f c = Rt) ∨
      f c = [xp blk R c]) :
    Rel M Xs (seqD ((cs.flatMap f).map dist)) (seqD (cs.map dist)) (cs.flatMap leaves) := by
  rw [List.map_flatMap]
  refine rel_seqD (fun c => (f c).map dist) dist leaves cs fun c hc => ?_
  rcases hf c hc with ⟨rfl, h⟩ | h
  · rw [h]; exact rel_block hRt
  · rw [h, List.map_singleton]; exact rel_single (ih c hc)

/-- **Step 3 (c), the order.** If the leaves of `blk` and of the run R are
    permutations of Xs, the orders drawn along the tree of p′ correspond to
    those drawn along the tree of p (`Corr`: X consecutive, in place of x),
    with the same weights. -/
theorem rel_xp (hblk : (leaves blk).Perm Xs) (hR : (R.flatMap leaves).Perm Xs) :
    ∀ t : Tr (Option O), Rel M Xs (dist (xp blk R t)) (dist t) (leaves t) := by
  refine Tr.ind (fun a => ?_) fun k cs ih => ?_
  · rcases a with _ | v
    · -- x itself
      have := rel_block (M := M) (R := [blk]) (by simpa using hblk)
      intro g' g H
      have h2 := this g' g H
      rw [List.map_singleton, E_seqD_single] at h2
      exact h2
    · intro g' g H
      simp only [xp, dist, E, List.map_singleton, List.sum_singleton, one_smul]
      exact H _ _ (.out v .nil) (List.Perm.refl _)
  · rw [leaves_node]
    cases k with
    | perm =>
      rw [xp, dist_perm, dist_perm, xpP_eq, List.map_map, permD_map, permD_map]
      refine rel_flatMap _ fun σ hσ => ?_
      have hσ' := List.mem_permutations.1 hσ
      refine Rel.scale (Rel.perm ?_ (hσ'.flatMap_right leaves)) _
      have := rel_seqD (M := M) (Xs := Xs) (fun c => [dist (xp blk R c)]) dist leaves σ
        fun c hc => rel_single (ih c (hσ'.subset hc))
      rwa [flatMap_single] at this
    | line =>
      rw [xp, dist_line, dist_line, xpL_eq, lineD, lineD]
      refine Rel.append (Rel.scale (rel_line blk R ih hR (xpc blk R) fun c _ => ?_) _)
        (Rel.scale ?_ _)
      · rcases xpc_eq blk R c with rfl | h
        · left; exact ⟨rfl, rfl⟩
        · right; exact h
      · rw [← List.map_reverse, ← List.map_reverse, List.reverse_flatMap]
        refine Rel.perm (rel_line blk R (fun c hc => ih c (List.mem_reverse.1 hc))
          (Rt := R.reverse) (((List.reverse_perm R).flatMap_right leaves).trans hR) _
            fun c _ => ?_)
          ((List.reverse_perm cs).flatMap_right leaves)
        rcases xpc_eq blk R c with rfl | h
        · left; exact ⟨rfl, rfl⟩
        · right; simp [h]

end Clones

/-! ### Condition 1′ for the order drawn along the tree -/

section Rule

open Narrowing NarrowingRule
open ClonesMaximal (merge)

variable {C : Type*}

/-- An order as a ballot: every candidate a class of its own. -/
def ballotOf (o : List C) : List (Finset C) := o.map fun c => {c}

/-- **The rule of Proposition 11**: the voters drawn in turn narrow the set
    F, and then the order drawn along the tree t narrows it to one
    lottery. -/
noncomputable def ruleT {β : Type*} [DecidableEq β] (w : β → ℝ) (D : Finset β)
    (bal : β → List (Finset C)) (F : Set (C → ℝ)) (t : Tr C) : C → ℝ :=
  DrawnVoters.E w D fun s =>
    E (dist t) fun o => pick (narrowL (ballotOf o) (narrowSeq (s.map bal) F))

variable {O X : Type*}

lemma corr_free {Xs : List (O ⊕ X)} {o' : List (O ⊕ X)} {o : List (Option O)}
    (h : Corr Xs o' o) (hn : none ∉ o) : ∃ B : List O, o = B.map some ∧ o' = B.map .inl := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | out v _ ih =>
    obtain ⟨B, rfl, rfl⟩ := ih (fun h' => hn (List.mem_cons_of_mem _ h'))
    exact ⟨v :: B, rfl, rfl⟩
  | blk K _ _ _ => exact absurd (List.mem_cons_self) hn

lemma corr_split {Xs : List (O ⊕ X)} {B : List (Option O)} (hB : none ∉ B) :
    ∀ (A : List (Option O)) (o' : List (O ⊕ X)), none ∉ A → Corr Xs o' (A ++ none :: B) →
      ∃ (A₀ B₀ : List O) (K : List (O ⊕ X)), K.Perm Xs ∧ A = A₀.map some ∧ B = B₀.map some ∧
        o' = A₀.map .inl ++ K ++ B₀.map .inl
  | [], o', _, h => by
    cases h with
    | blk K hK h' =>
      obtain ⟨B₀, rfl, rfl⟩ := corr_free h' hB
      exact ⟨[], B₀, K, hK, rfl, rfl, rfl⟩
  | a :: A, o', hA, h => by
    cases h with
    | out v h' =>
      obtain ⟨A₀, B₀, K, hK, rfl, rfl, rfl⟩ :=
        corr_split hB A _ (fun h'' => hA (List.mem_cons_of_mem _ h'')) h'
      exact ⟨v :: A₀, B₀, K, hK, rfl, rfl, rfl⟩
    | blk K hK h' => exact absurd List.mem_cons_self hA

lemma exists_inr : ∀ K : List (O ⊕ X), (∀ a ∈ K, ∃ k, a = .inr k) → ∃ K' : List X, K = K'.map .inr
  | [], _ => ⟨[], rfl⟩
  | a :: K, h => by
    obtain ⟨k, rfl⟩ := h a (by simp)
    obtain ⟨K', rfl⟩ := exists_inr K fun b hb => h b (by simp [hb])
    exact ⟨k :: K', rfl⟩

variable {O X : Type*} [Fintype O] [Fintype X] [DecidableEq O] [DecidableEq X]

omit [DecidableEq X] in
lemma pre_some (v : O) : pre (X := X) ({some v} : Finset (Option O)) = {.inl v} := by
  ext c; cases c <;> simp [pre, Schulze.proj]

omit [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X] in
lemma img_single (k : X) : img (O := O) ({k} : Finset X) = {.inr k} := by simp [img]

/-- The clones, in some order, as candidates of p′. -/
noncomputable def Xs (O X : Type*) [Fintype X] : List (O ⊕ X) :=
  (Finset.univ : Finset X).toList.map .inr

omit [DecidableEq X] in
/-- **The order, one draw.** For corresponding orders o′ of p′ and o of p,
    where o is a permutation of the candidates of p, the lottery that o′
    leaves from S ⊗ E, merged, is the lottery that o leaves from S. -/
lemma order_step {S : Set (Option O → ℝ)} {E' : Set (X → ℝ)} (hS : IsCompact S)
    (hSne : S.Nonempty) (hS0 : ∀ s ∈ S, 0 ≤ s none) (hE : IsCompact E') (hEne : E'.Nonempty)
    (hEd : Narrowing.Div E') {L : List (Option O)} (hnd : L.Nodup) (hall : ∀ c, c ∈ L)
    {o' : List (O ⊕ X)} {o : List (Option O)} (hc : Corr (Xs O X) o' o) (hp : o.Perm L) :
    merge (pick (narrowL (ballotOf o') (tensor S E'))) = pick (narrowL (ballotOf o) S) := by
  classical
  have hnd' : o.Nodup := hp.nodup_iff.2 hnd
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (hp.mem_iff.2 (hall none))
  have hA : none ∉ A := fun h => by
    have := List.nodup_append.1 hnd'
    exact this.2.2 none h none List.mem_cons_self rfl
  have hB : none ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
  obtain ⟨A₀, B₀, K, hK, rfl, rfl, rfl⟩ := corr_split hB A o' hA hc
  obtain ⟨K', rfl⟩ := exists_inr K fun a ha => by
    have := hK.subset ha
    simp only [Xs, List.mem_map] at this
    obtain ⟨k, -, rfl⟩ := this
    exact ⟨k, rfl⟩
  set A₁ : List (Finset (Option O)) := A₀.map fun v => {some v}
  set B₁ : List (Finset (Option O)) := B₀.map fun v => {some v}
  have hcov : ∀ k, ∃ Kc ∈ K'.map (fun k => ({k} : Finset X)), k ∈ Kc := by
    intro k
    have : (Sum.inr k : O ⊕ X) ∈ K'.map .inr := hK.symm.subset (by simp [Xs])
    obtain ⟨k', hk', hkk⟩ := List.mem_map.1 this
    exact ⟨{k}, List.mem_map.2 ⟨k', hk', by rw [Sum.inr_injective hkk]⟩, by simp⟩
  have h1 : ballotOf (A₀.map .inl ++ K'.map .inr ++ B₀.map .inl) =
      A₁.map pre ++ (K'.map fun k => ({k} : Finset X)).map img ++ B₁.map pre := by
    simp [ballotOf, A₁, B₁, Function.comp_def, pre_some, img_single]
  have h2 : ballotOf (A₀.map some ++ none :: B₀.map some) = A₁ ++ [{none}] ++ B₁ := by
    simp [ballotOf, A₁, B₁, Function.comp_def]
  rw [h1, h2]
  have h4 := step4 A₁ B₁ hcov hS hSne hS0 hE hEne hEd
  refine merge_pick h4 (narrowL_compact _ hS hSne).2 (narrowL_strict (fun c => ?_) S)
  rw [← h2]
  exact List.mem_map.2 ⟨c, hp.mem_iff.2 (hall c), rfl⟩

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

omit [DecidableEq X] in
/-- **Condition 1′ with orders that correspond**, for compact nonempty sets F
    of lotteries of p and E of divisions. The tree t of p has every candidate
    as a leaf exactly once; the orders drawn along the tree t′ of p′
    correspond to those drawn along t (`Rel`). The ballots are as in
    `NarrowingRule.clones_rule`. -/
theorem clones_ruleR {F : Set (Option O → ℝ)} {E' : Set (X → ℝ)} (hF : IsCompact F)
    (hFne : F.Nonempty) (hF0 : ∀ s ∈ F, 0 ≤ s none) (hE : IsCompact E') (hEne : E'.Nonempty)
    (hEd : Narrowing.Div E')
    (w : β → ℝ) {D : Finset β} (hpos : ∀ b ∈ D, 0 < w b)
    (bal' : β → List (Finset (O ⊕ X))) (bal : γ → List (Finset (Option O))) (m : β → γ)
    (rX : β → List (Finset X)) (hform : ∀ b, Form (bal' b) (bal (m b)) (rX b))
    (t : Tr (Option O)) (hnd : (leaves t).Nodup) (hall : ∀ c, c ∈ leaves t)
    (t' : Tr (O ⊕ X)) (hrel : Rel (Option O → ℝ) (Xs O X) (dist t') (dist t) (leaves t)) :
    merge (ruleT w D bal' (tensor F E') t') =
      ruleT (fun c => ∑ b ∈ D.filter (fun b => m b = c), w b) (D.image m) bal F t := by
  show mergeL _ = _
  unfold ruleT
  refine DrawnVoters.E_clones m w hpos mergeL _ _ fun s => ?_
  set S := narrowSeq (s.map (bal ∘ m)) F
  set E'' := narrowSeq (s.map rX) E'
  have hseq : narrowSeq (s.map bal') (tensor F E') = tensor S E'' := by
    have := step2_seq (s.map fun b => (bal' b, bal (m b), rX b))
      (fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        exact hform b) hF hFne hF0 hE hEne hEd
    rw [List.map_map, List.map_map, List.map_map] at this
    exact this
  have hS : narrowSeq ((DrawnVoters.newImgs m ∅ s).map bal) F = S := by
    have := narrowSeq_newImgs m bal s ∅ [] (by simp) F
    simpa using this.symm
  have hSc := narrowSeq_compact (s.map (bal ∘ m)) hF hFne
  have hEc := narrowSeq_compact (s.map rX) hE hEne
  rw [hS, E_lin, hseq]
  exact hrel _ _ fun o' o hc hp => order_step hSc.1 hSc.2
    (fun q hq => hF0 q (narrowSeq_subset _ F hq)) hEc.1 hEc.2
    (fun e he => hEd e (narrowSeq_subset _ E' he)) hnd hall hc hp

omit [DecidableEq X] in
/-- **Condition 1′ with the order drawn along the tree**, for compact
    nonempty sets F of lotteries of p and E of divisions. The tree t of p
    has every candidate as a leaf exactly once; the tree of p′ is
    `xp blk R t`, where the leaves of `blk` and of R are the clones, each
    once. The ballots are as in `NarrowingRule.clones_rule`. -/
theorem clones_ruleT {F : Set (Option O → ℝ)} {E' : Set (X → ℝ)} (hF : IsCompact F)
    (hFne : F.Nonempty) (hF0 : ∀ s ∈ F, 0 ≤ s none) (hE : IsCompact E') (hEne : E'.Nonempty)
    (hEd : Narrowing.Div E')
    (w : β → ℝ) {D : Finset β} (hpos : ∀ b ∈ D, 0 < w b)
    (bal' : β → List (Finset (O ⊕ X))) (bal : γ → List (Finset (Option O))) (m : β → γ)
    (rX : β → List (Finset X)) (hform : ∀ b, Form (bal' b) (bal (m b)) (rX b))
    (t : Tr (Option O)) (hnd : (leaves t).Nodup) (hall : ∀ c, c ∈ leaves t)
    (blk : Tr (O ⊕ X)) (R : List (Tr (O ⊕ X))) (hblk : (leaves blk).Perm (Xs O X))
    (hR : (R.flatMap leaves).Perm (Xs O X)) :
    merge (ruleT w D bal' (tensor F E') (xp blk R t)) =
      ruleT (fun c => ∑ b ∈ D.filter (fun b => m b = c), w b) (D.image m) bal F t :=
  clones_ruleR hF hFne hF0 hE hEne hEd w hpos bal' bal m rX hform t hnd hall _
    (rel_xp blk R hblk hR t)

omit [DecidableEq X] in
/-- **Condition 1′ of Proposition 11**: maximal lotteries on rankings with
    equal ranks, with ties broken by voters drawn in turn and then by an
    order drawn along the tree of clone sets. With the margins as in
    `ClonesMaximal.CloneMargins`, the ballots of p′ of the form of Step 1,
    and the tree of p′ arising from that of p as in Step 3 (c) (`xp`), the
    lottery of the rule for p′, merged, is the lottery of the rule for p. -/
theorem prop11_clones_tree [Nonempty X] {G : Option O → Option O → ℝ}
    {G' : O ⊕ X → O ⊕ X → ℝ} {H : X → X → ℝ} (hG : ClonesMaximal.Skew G)
    (hH : ClonesMaximal.Skew H) (hc : ClonesMaximal.CloneMargins G G' H)
    (w : β → ℝ) {D : Finset β} (hpos : ∀ b ∈ D, 0 < w b)
    (bal' : β → List (Finset (O ⊕ X))) (bal : γ → List (Finset (Option O))) (m : β → γ)
    (rX : β → List (Finset X)) (hform : ∀ b, Form (bal' b) (bal (m b)) (rX b))
    (t : Tr (Option O)) (hnd : (leaves t).Nodup) (hall : ∀ c, c ∈ leaves t)
    (blk : Tr (O ⊕ X)) (R : List (Tr (O ⊕ X))) (hblk : (leaves blk).Perm (Xs O X))
    (hR : (R.flatMap leaves).Perm (Xs O X)) :
    merge (ruleT w D bal' (MaximalLotteries.maxSet G') (xp blk R t)) =
      ruleT (fun c => ∑ b ∈ D.filter (fun b => m b = c), w b) (D.image m) bal
        (MaximalLotteries.maxSet G) t := by
  rw [maxSet_tensor hG hH hc]
  obtain ⟨f, hf⟩ := MaximalLotteries.exists_maxL hG
  obtain ⟨e, he⟩ := MaximalLotteries.exists_maxL hH
  exact clones_ruleT (MaximalLotteries.isCompact_maxSet G) ⟨f, hf⟩ (fun s hs => hs.1 none)
    (MaximalLotteries.isCompact_maxSet H) ⟨e, he⟩ (fun e he => ⟨he.1, he.2.1⟩) w hpos bal' bal
    m rX hform t hnd hall blk R hblk hR

end Rule

end CloneOrder
