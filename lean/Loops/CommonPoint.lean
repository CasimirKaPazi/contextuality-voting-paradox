/-
  One lemma for a point left in place: *Loops of Relations*
  (`notes/loops/loops-of-relations.md`, Section 5), Lemma 4 and Propositions 5
  and 6.

  * `junctions`: Lemma 4. Values at junctions that follow from the value at a
    root by functions, joined by relations, are the common fixed points of the
    relations carried back to the root. One loop is the case of one junction
    (`loop_case`, with `Loops.prop1a`).
  * `orbit_case`: the isotropy lemma at one orbit, from `junctions`: an
    equivariant assignment on the orbit of p with the value y at p exists
    exactly when the stabiliser of p fixes y.
  * `shared_arc`: two loops that share an arc given by a relation can each close
    at the one value of the root without closing together.
  * `Spliced`, `spliced_common`: Proposition 5. In a family of relations closed
    under splicing, a common fixed point exists exactly when every member has
    one. `adversary_spliced`, `adversary_case`: the loop with an adversary is of
    this kind, which gives Proposition 3 of the note.
  * `klein`: commuting maps of order two, closed under composition, each with a
    fixed point and none in common. `spliced_perm`: a family of permutations
    that contains the identity and is closed under splicing is the identity.
  * `splicedK_common`: Proposition 6, for channels. A lottery that every member
    of a spliced family leaves in place is carried by strategies at which all
    members agree, and what these lead to is carried as well. `agree_common`:
    conversely a lottery carried by values at which all members agree, and left
    in place by one member, is left in place by all. `unrestricted`: if the
    family answers with the same channel from every value, all answers are then
    one lottery.

  Not here: that a closed set on which all members agree carries a lottery left
  in place by one member (a finite channel has an invariant lottery, cited).
-/
module

public import Mathlib
public import Loops.LoopsOfRelations

@[expose] public section

open Finset

namespace CommonPoint

/-! ### The lemma -/

/-- **Lemma 4.** -/
theorem junctions {J F : Type*} {Y : J → Type*} (o : J) (t : ∀ j, Y o → Y j)
    (ht : ∀ y, t o y = y) (s e : F → J) (M : ∀ f, Y (s f) → Y (e f) → Prop) (y : Y o) :
    (∃ v : ∀ j, Y j, v o = y ∧ (∀ j, v j = t j (v o)) ∧ ∀ f, M f (v (s f)) (v (e f))) ↔
      ∀ f, M f (t (s f) y) (t (e f) y) := by
  constructor
  · rintro ⟨v, rfl, hv, hM⟩ f
    rw [← hv, ← hv]
    exact hM f
  · intro h
    exact ⟨fun j => t j y, ht y, fun j => by simp only [ht], h⟩

/-- One loop: one junction, and the monodromy as the only relation. -/
theorem loop_case {V : Type*} (R : ℕ → V → V → Prop) {n : ℕ} (hn : 0 < n) :
    Loops.Section R n ↔ ∃ y, ∀ _ : Unit, Loops.Chain R n y y := by
  rw [Loops.prop1a R hn]
  simp only [forall_const]

/-- **The isotropy lemma at one orbit.** The junctions are the points of the
    orbit, the functions are chosen renamings, and the relations are all
    renamings between points of the orbit. -/
theorem orbit_case {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] (p : X) (y : Y) :
    (∃ v : MulAction.orbit G p → Y, v ⟨p, MulAction.mem_orbit_self p⟩ = y ∧
      ∀ (g : G) q, v (g • q) = g • v q) ↔ ∀ h ∈ MulAction.stabilizer G p, h • y = y := by
  classical
  let o : MulAction.orbit G p := ⟨p, MulAction.mem_orbit_self p⟩
  have hex : ∀ q : MulAction.orbit G p, ∃ g : G, g • o = q := fun q => by
    obtain ⟨g, hg⟩ := q.2
    exact ⟨g, Subtype.ext hg⟩
  choose c hc using hex
  let t : MulAction.orbit G p → Y → Y := fun q y => if q = o then y else c q • y
  have key := junctions (Y := fun _ => Y) o t (fun y => by simp [t])
    (fun f : G × MulAction.orbit G p => f.2) (fun f => f.1 • f.2) (fun f a b => b = f.1 • a) y
  have hstab : ∀ h : G, h • o = o ↔ h ∈ MulAction.stabilizer G p := fun h => by
    rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  -- the renaming used at each point
  let d : MulAction.orbit G p → G := fun q => if q = o then 1 else c q
  have hd : ∀ q, d q • o = q := fun q => by
    by_cases h : q = o
    · simp [d, h]
    · simp only [d, h, ite_false]; exact hc q
  have htd : ∀ q y, t q y = d q • y := fun q y => by
    by_cases h : q = o <;> simp [t, d, h]
  constructor
  · rintro ⟨v, hv, he⟩ h hh
    have := he h o
    rw [(hstab h).2 hh] at this
    rw [← hv]
    exact this.symm
  · intro hfix
    obtain ⟨v, hv, -, hM⟩ := key.2 fun ⟨g, q⟩ => by
      simp only [htd]
      have hm : ((d (g • q))⁻¹ * g * d q) ∈ MulAction.stabilizer G p := by
        rw [← hstab, mul_smul, mul_smul, hd, inv_smul_eq_iff, hd]
      have := hfix _ hm
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
      exact this.symm
    exact ⟨v, hv, fun g q => hM (g, q)⟩

/-- Two loops through the root 0 that share an arc: from the root to x by any
    value, and back from x = false in one loop and from x = true in the other.
    Each closes, and no value of x closes both. -/
theorem shared_arc : ∃ S₁ S₂ : Bool → Prop,
    (∃ x, S₁ x) ∧ (∃ x, S₂ x) ∧ ¬ ∃ x, S₁ x ∧ S₂ x :=
  ⟨(· = false), (· = true), ⟨_, rfl⟩, ⟨_, rfl⟩, by simp⟩

/-! ### Splicing -/

/-- A family of relations is spliced if any choice of a member for every value
    is followed, value by value, by one member. -/
def Spliced {F Y : Type*} (M : F → Y → Y → Prop) : Prop :=
  ∀ c : Y → F, ∃ f, ∀ b y, M f b y ↔ M (c b) b y

/-- **Proposition 5.** -/
theorem spliced_common {F Y : Type*} {M : F → Y → Y → Prop} (hM : Spliced M) :
    (∃ b, ∀ f, M f b b) ↔ ∀ f, ∃ b, M f b b := by
  refine ⟨fun ⟨b, hb⟩ f => ⟨b, hb f⟩, fun h => ?_⟩
  by_contra hne
  push Not at hne
  choose c hc using hne
  obtain ⟨f, hf⟩ := hM c
  obtain ⟨b, hb⟩ := h f
  exact hc b ((hf b b).1 hb)

/-- The monodromies of the loop with an adversary: the opponents play a function
    inside A, the strategist answers by BR. -/
def adversary {B C : Type*} (A : B → C → Prop) (BR : C → B → Prop)
    (f : {f : B → C // ∀ b, A b (f b)}) (b b' : B) : Prop := BR (f.1 b) b'

theorem adversary_spliced {B C : Type*} (A : B → C → Prop) (BR : C → B → Prop) :
    Spliced (adversary A BR) := fun c =>
  ⟨⟨fun b => (c b).1 b, fun b => (c b).2 b⟩, fun _ _ => Iff.rfl⟩

/-- Proposition 3 of the note from Proposition 5. -/
theorem adversary_case {B C : Type*} {A : B → C → Prop} (hA : ∀ b, ∃ c, A b c)
    (BR : C → B → Prop) :
    (∃ b, ∀ c, A b c → BR c b) ↔ ∀ f : B → C, (∀ b, A b (f b)) → ∃ b, BR (f b) b := by
  classical
  have h := spliced_common (adversary_spliced A BR)
  have hl : (∃ b, ∀ f, adversary A BR f b b) ↔ ∃ b, ∀ c, A b c → BR c b := by
    refine exists_congr fun b => ⟨fun h c hc => ?_, fun h f => h _ (f.2 b)⟩
    choose g hg using hA
    have := h ⟨Function.update g b c, fun x => by
      by_cases hx : x = b
      · subst hx; simpa using hc
      · simpa [Function.update_of_ne hx] using hg x⟩
    simpa [adversary] using this
  rw [← hl, h]
  exact ⟨fun h f hf => h ⟨f, hf⟩, fun h f => h f.1 f.2⟩

/-- Three commuting maps of order two on six points, the third the product of
    the other two: each has a fixed point, and none is common. -/
theorem klein : ∃ a b : Equiv.Perm (Fin 6), a * a = 1 ∧ b * b = 1 ∧ a * b = b * a ∧
    (∃ x, a x = x) ∧ (∃ x, b x = x) ∧ (∃ x, (a * b) x = x) ∧ ¬ ∃ x, a x = x ∧ b x = x :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 4 5, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- A spliced family of permutations that contains the identity contains nothing
    else. -/
theorem spliced_perm {Y : Type*} (S : Set (Equiv.Perm Y)) (h1 : 1 ∈ S)
    (hS : Spliced fun (g : S) x y => g.1 x = y) : ∀ g ∈ S, g = 1 := by
  classical
  intro g hg
  ext b
  by_contra hb
  obtain ⟨f, hf⟩ := hS fun x => if x = b then ⟨g, hg⟩ else ⟨1, h1⟩
  have e1 : f.1 b = g b := (hf b (g b)).2 (by simp)
  have e2 : f.1 (g b) = g b := (hf (g b) (g b)).2 (by
    have : g b ≠ b := hb
    simp [this])
  exact hb (f.1.injective (e2.trans e1.symm))

/-! ### Channels -/

section Channels

variable {F Y : Type*} [Fintype Y]

/-- A family of channels is spliced if any choice of a member for every value is
    followed, row by row, by one member. -/
def SplicedK (K : F → Y → Y → ℝ) : Prop := ∀ c : Y → F, ∃ f, ∀ b, K f b = K (c b) b

/-- The lottery μ is left in place by the channel K. -/
def Rests (μ : Y → ℝ) (K : Y → Y → ℝ) : Prop := ∀ y, ∑ b, μ b * K b y = μ y

/-- **Proposition 6, first half.** A lottery that every member of a spliced
    family leaves in place has positive probability only at values at which all
    members agree, and these lead only to values with positive probability. -/
theorem splicedK_common {K : F → Y → Y → ℝ} (hK : SplicedK K) {μ : Y → ℝ} (hμ : ∀ b, 0 ≤ μ b)
    (hnn : ∀ f b y, 0 ≤ K f b y) (h : ∀ f, Rests μ (K f)) {b : Y} (hb : 0 < μ b) :
    (∀ f g, K f b = K g b) ∧ ∀ f y, 0 < K f b y → 0 < μ y := by
  classical
  refine ⟨fun f g => ?_, fun f y hy => ?_⟩
  · obtain ⟨k, hk⟩ := hK fun x => if x = b then g else f
    funext y
    have hd : ∑ x, μ x * (K k x y - K f x y) = 0 := by
      simp only [mul_sub, sum_sub_distrib, h k y, h f y, sub_self]
    rw [sum_eq_single b] at hd
    · have hkb : K k b = K g b := by simpa using hk b
      rw [hkb] at hd
      rcases mul_eq_zero.1 hd with h0 | h0
      · exact absurd h0 hb.ne'
      · linarith
    · intro x _ hx
      have : K k x = K f x := by simpa [hx] using hk x
      rw [this, sub_self, mul_zero]
    · intro hx; exact absurd (mem_univ b) hx
  · rw [← h f y]
    exact (mul_pos hb hy).trans_le
      (single_le_sum (f := fun x => μ x * K f x y) (fun x _ => mul_nonneg (hμ x) (hnn f x y))
        (mem_univ b))

/-- **Proposition 6, second half.** No splicing is needed. -/
theorem agree_common {K : F → Y → Y → ℝ} {μ : Y → ℝ}
    (ha : ∀ b, μ b ≠ 0 → ∀ f g, K f b = K g b) {f : F} (hf : Rests μ (K f)) (g : F) :
    Rests μ (K g) := fun y => by
  rw [← hf y]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : μ b = 0
  · simp [hb]
  · rw [ha b hb g f]

/-- Opponents who can answer anything: if every function from strategies to
    answers is allowed and some lottery is left in place by all of them, the
    strategist gives the same lottery to every answer. -/
theorem unrestricted {C : Type*} (β : C → Y → ℝ) (hβ : ∀ c y, 0 ≤ β c y) {μ : Y → ℝ}
    (hμ : ∀ b, 0 ≤ μ b) (h1 : ∑ b, μ b = 1) (h : ∀ f : Y → C, Rests μ fun b => β (f b))
    (c c' : C) : β c = β c' := by
  obtain ⟨b, hb⟩ : ∃ b, 0 < μ b := by
    by_contra hne
    push Not at hne
    have : ∑ b, μ b ≤ 0 := sum_nonpos fun b _ => hne b
    linarith
  exact (splicedK_common (K := fun (f : Y → C) b => β (f b)) (fun k => ⟨fun b => k b b, fun _ => rfl⟩)
    hμ (fun _ _ _ => hβ _ _) h hb).1 (fun _ => c) (fun _ => c')

end Channels

end CommonPoint
