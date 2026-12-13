/-
  The lemma on restriction of *A Table of Conflicts by Level and Exit* (`notes/consistency/table-of-conflicts.md`,
  Section 5), in the frame of `Scenarios.lean`.

  A restriction of a scenario S on variables `V` to a scenario S′ on variables `V′` (`Restr`) is
  an injective map ι : V′ → V of the variables that takes every context of S′ to a context of S,
  such that an assignment admissible in the image context is admissible in the context of S′
  (`push` carries a local assignment of S′ along ι). The note keeps some of the variables and
  contexts of S with the same admissible values; that is the case of an inclusion of variables
  with admissibility unchanged. Only one direction of "the same admissible values" is used. With
  an injection rather than a subset the lemma applies to scenarios built on their own types, as
  the electorate scenarios for different bounds are.

  For the symmetries, the note takes a subgroup H of G that takes S′ to itself. Here S′ carries
  its own symmetry Y′ with group H, and a map φ : H → G is asked for under which the actions on
  global assignments agree along ι (`hφ` in `symGlobal`); a subgroup acting by restriction is
  the case of an inclusion. The map need not be a homomorphism.

  * `model`: an empirical model of S, read on the images of the contexts of S′, is an empirical
    model of S′ (`pull`);
  * `global`: a global section of S, composed with ι, is a global section of S′;
  * `symGlobal`: and a symmetric one is symmetric;
  * `level`: the level of a scenario as a number (4 if a symmetric global section exists, else 3
    if a global section exists, else 2 if an empirical model exists, else 1), matched with the
    four levels of `Scenarios.lean` (`level_eq_one_iff` to `level_eq_four_iff`);
  * `level_le`: **the lemma**: the level of S′ relative to H is at least the level of S relative
    to G.

  Example: the electorate scenario for at most m voters is a restriction of the one for at most n
  voters when m ≤ n (`ElectorateScenario.scen`), with the renamings of the alternatives on both
  sides, so its level is at least as high (`electorate_level_le`). The levels themselves are
  computed in `ElectorateScenario.lean` and `DoubleCover8.lean`.

  Not here: the two cases of merging in the note (two alternatives with four voters; Arrow's
  scenario with voters merged), which are elementary and are not needed for the lemma.
-/

module

public import Consistency.ElectorateScenario

@[expose] public section

open Finset Scenarios

namespace Restriction

variable {V V' O : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  [Fintype O] [DecidableEq O]

/-- A local assignment on `V′` carried along `ι` to `V`: `none` off the image of `ι`. -/
noncomputable def push (ι : V' → V) (ρ : Loc V' O) : Loc V O := Function.extend ι ρ (fun _ => none)

section push

variable {ι : V' → V} (hι : Function.Injective ι)
include hι

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype O] [DecidableEq O] in
lemma push_apply (ρ : Loc V' O) (v : V') : push ι ρ (ι v) = ρ v := hι.extend_apply _ _ _

omit hι [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype O] [DecidableEq O] in
lemma push_out (ρ : Loc V' O) {v : V} (hv : ∀ v', ι v' ≠ v) : push ι ρ v = none :=
  Function.extend_apply' _ _ _ (fun ⟨v', h⟩ => hv v' h)

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype O] [DecidableEq O] in
lemma push_inj : Function.Injective (push (O := O) ι) := by
  intro ρ ρ' h
  funext v
  rw [← push_apply hι ρ v, ← push_apply hι ρ' v, h]

omit [Fintype V] [Fintype V'] [Fintype O] [DecidableEq O] in
lemma push_ofGlobal (c : Finset V') (f : V → O) :
    push ι (ofGlobal c (f ∘ ι)) = ofGlobal (c.image ι) f := by
  funext v
  by_cases hv : ∃ v', ι v' = v
  · obtain ⟨v', rfl⟩ := hv
    rw [push_apply hι]
    simp [ofGlobal, hι.mem_finset_image]
  · push Not at hv
    rw [push_out _ hv]
    have : v ∉ c.image ι := by
      simp only [mem_image, not_exists, not_and]
      exact fun v' _ => hv v'
    simp [ofGlobal, this]

omit [Fintype V] [Fintype V'] [Fintype O] [DecidableEq O] in
lemma push_restr (T : Finset V') (ρ : Loc V' O) :
    push ι (restr T ρ) = restr (T.image ι) (push ι ρ) := by
  funext v
  by_cases hv : ∃ v', ι v' = v
  · obtain ⟨v', rfl⟩ := hv
    simp only [push_apply hι, restr, hι.mem_finset_image]
  · push Not at hv
    rw [push_out _ hv]
    simp [restr, push_out _ hv]

omit [Fintype V] [Fintype V'] [Fintype O] [DecidableEq O] in
/-- Every global assignment restricted to the image of a context is a pushed one. -/
lemma ofGlobal_image (c : Finset V') (f : V → O) :
    ofGlobal (c.image ι) f = push ι (ofGlobal c (f ∘ ι)) :=
  (push_ofGlobal hι c f).symm

/-- A sum over local assignments on `V′`, read along `ι`, is the sum over local assignments on
`V` when the summand vanishes off the image of `push`. -/
lemma sum_push (g : Loc V O → ℝ) (hg : ∀ ρ, g ρ ≠ 0 → ∃ ρ', ρ = push ι ρ') :
    ∑ ρ', g (push ι ρ') = ∑ ρ, g ρ := by
  classical
  rw [← sum_image (fun a _ b _ h => push_inj hι h)]
  refine sum_subset (subset_univ _) (fun ρ _ hρ => ?_)
  by_contra h
  obtain ⟨ρ', rfl⟩ := hg ρ h
  exact hρ (mem_image_of_mem _ (mem_univ ρ'))

end push

/-- A restriction of `S` to `S′`: an injection of the variables that takes the contexts of `S′`
to contexts of `S`, with admissibility in the image context implying admissibility in `S′`. -/
structure Restr (S' : Scenario V' O) (S : Scenario V O) where
  ι : V' → V
  inj : Function.Injective ι
  ctx : ∀ c ∈ S'.ctx, c.image ι ∈ S.ctx
  adm : ∀ c ∈ S'.ctx, ∀ ρ, S.adm (c.image ι) (push ι ρ) → S'.adm c ρ

variable {G H : Type*} [Group G] [Group H]

namespace Restr

variable {S' : Scenario V' O} {S : Scenario V O} (R : Restr S' S)

omit [Fintype V] [Fintype V'] [Fintype O] [DecidableEq O] in
/-- A global section of `S`, read along `ι`, is a global section of `S′`. -/
theorem global {f : V → O} (hf : IsGlobal S f) : IsGlobal S' (f ∘ R.ι) := by
  intro c hc
  refine R.adm c hc _ ?_
  rw [push_ofGlobal R.inj]
  exact hf _ (R.ctx c hc)

/-- An empirical model of `S`, read on the images of the contexts of `S′`. -/
noncomputable def pull (e : Finset V → Loc V O → ℝ) (c : Finset V') (ρ : Loc V' O) : ℝ :=
  e (c.image R.ι) (push R.ι ρ)

/-- **An empirical model of `S` restricts to one of `S′`.** -/
theorem model {e : Finset V → Loc V O → ℝ} (he : Model S e) : Model S' (pull R e) := by
  have hrange : ∀ c ∈ S'.ctx, ∀ ρ, e (c.image R.ι) ρ ≠ 0 → ∃ ρ', ρ = push R.ι ρ' := by
    intro c hc ρ hρ
    obtain ⟨-, f, rfl⟩ := he.supp _ (R.ctx c hc) ρ hρ
    exact ⟨_, ofGlobal_image R.inj c f⟩
  have hmarg : ∀ c ∈ S'.ctx, ∀ T τ,
      marg (pull R e c) T τ = marg (e (c.image R.ι)) (T.image R.ι) (push R.ι τ) := by
    intro c hc T τ
    unfold marg pull
    rw [sum_filter, sum_filter]
    rw [← sum_push R.inj
      (fun ρ => if restr (T.image R.ι) ρ = push R.ι τ then e (c.image R.ι) ρ else 0)
      (fun ρ h => hrange c hc ρ (by intro h0; simp [h0] at h))]
    refine sum_congr rfl (fun ρ _ => ?_)
    rw [← push_restr R.inj]
    exact if_congr (push_inj R.inj).eq_iff.symm rfl rfl
  refine ⟨fun c ρ => he.nonneg _ _, ?_, ?_, ?_⟩
  · intro c hc
    unfold pull
    rw [sum_push R.inj _ (hrange c hc)]
    exact he.total _ (R.ctx c hc)
  · intro c hc ρ hρ
    obtain ⟨ha, f, hf⟩ := he.supp _ (R.ctx c hc) _ hρ
    refine ⟨R.adm c hc ρ ha, f ∘ R.ι, push_inj R.inj ?_⟩
    rw [hf, push_ofGlobal R.inj]
  · intro c hc c' hc' τ
    rw [hmarg c hc, hmarg c' hc', image_inter _ _ R.inj]
    exact he.compat _ (R.ctx c hc) _ (R.ctx c' hc') _

omit [Fintype V] [Fintype V'] [Fintype O] [DecidableEq O] in
/-- A symmetric global section of `S`, read along `ι`, is a symmetric global section of `S′`,
when the actions on global assignments agree along `ι`. -/
theorem symGlobal (Y : Symmetry S G) (Y' : Symmetry S' H) (φ : H → G)
    (hφ : ∀ h f, Y'.onA h (f ∘ R.ι) = Y.onA (φ h) f ∘ R.ι) {f : V → O}
    (hf : IsSymGlobal Y f) : IsSymGlobal Y' (f ∘ R.ι) :=
  ⟨R.global hf.1, fun h => by rw [hφ, hf.2]⟩

end Restr

/-! ### The level as a number -/

open Classical in
/-- The level of a scenario with a symmetry, as a number from 1 to 4. -/
noncomputable def level {S : Scenario V O} (Y : Symmetry S G) : ℕ :=
  if ∃ f, IsSymGlobal Y f then 4 else if ∃ f, IsGlobal S f then 3 else if ∃ e, Model S e then 2
  else 1

section levels

variable {S : Scenario V O} (Y : Symmetry S G)

lemma level_eq_four_iff : level Y = 4 ↔ Level4 Y := by
  unfold level Level4; split_ifs <;> simp_all

lemma level_eq_three_iff : level Y = 3 ↔ Level3 Y := by
  unfold level Level3; split_ifs <;> simp_all

lemma level_eq_two_iff : level Y = 2 ↔ Level2 S := by
  have hgm : (∃ f, IsGlobal S f) → ∃ e, Model S e := fun ⟨_, hs⟩ => ⟨_, (point_model hs).1⟩
  have hsg : (∃ f, IsSymGlobal Y f) → ∃ f, IsGlobal S f := fun ⟨f, hf, _⟩ => ⟨f, hf⟩
  unfold level Level2; split_ifs <;> simp_all

lemma level_eq_one_iff : level Y = 1 ↔ Level1 S := by
  have hgm : (∃ f, IsGlobal S f) → ∃ e, Model S e := fun ⟨_, hs⟩ => ⟨_, (point_model hs).1⟩
  have hsg : (∃ f, IsSymGlobal Y f) → ∃ f, IsGlobal S f := fun ⟨f, hf, _⟩ => ⟨f, hf⟩
  unfold level Level1; split_ifs <;> simp_all

end levels

/-- **The lemma on restriction**: the level of `S′` relative to `H` is at least the level of `S`
relative to `G`. -/
theorem Restr.level_le {S' : Scenario V' O} {S : Scenario V O} (R : Restr S' S)
    (Y : Symmetry S G) (Y' : Symmetry S' H) (φ : H → G)
    (hφ : ∀ h f, Y'.onA h (f ∘ R.ι) = Y.onA (φ h) f ∘ R.ι) : level Y ≤ level Y' := by
  have h4 : (∃ f, IsSymGlobal Y f) → ∃ f, IsSymGlobal Y' f :=
    fun ⟨f, hf⟩ => ⟨_, R.symGlobal Y Y' φ hφ hf⟩
  have h3 : (∃ f, IsGlobal S f) → ∃ f, IsGlobal S' f := fun ⟨f, hf⟩ => ⟨_, R.global hf⟩
  have h2 : (∃ e, Model S e) → ∃ e, Model S' e := fun ⟨e, he⟩ => ⟨_, R.model he⟩
  unfold level
  split_ifs <;> simp_all

/-! ### Example: the electorate scenario for fewer voters -/

section electorate

open ElectorateScenario

/-- A non-empty profile of at most m voters is one of at most n voters. -/
def incl {m n : ℕ} (hmn : m ≤ n) (v : ElectorateScenario.V m) : ElectorateScenario.V n := ⟨v.1, v.2.1, v.2.2.trans hmn⟩

lemma incl_inj {m n : ℕ} (hmn : m ≤ n) : Function.Injective (incl hmn) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : ElectorateScenario.V n => x.1) h)

/-- The electorate scenario for at most m voters is a restriction of the one for at most n. -/
noncomputable def electorate {m n : ℕ} (hmn : m ≤ n) : Restr (scen m) (scen n) where
  ι := incl hmn
  inj := incl_inj hmn
  ctx c hc := by
    obtain ⟨p, q, r, hr, rfl⟩ := mem_ctx.mp hc
    exact mem_ctx.mpr ⟨incl hmn p, incl hmn q, incl hmn r, hr, by simp [image_insert]⟩
  adm c hc ρ h := by
    have hp : ∀ v, push (incl hmn) ρ (incl hmn v) = ρ v := push_apply (incl_inj hmn) ρ
    refine ⟨fun r hr x y hcw hy => ?_, fun p q r hr hcq x hpx hqx => ?_⟩
    · exact h.1 (incl hmn r) (mem_image_of_mem _ hr) x y hcw (by rw [hp]; exact hy)
    · have := h.2 (incl hmn p) (incl hmn q) (incl hmn r) hr (by rw [hcq]; simp [image_insert]) x
        (by rw [hp]; exact hpx) (by rw [hp]; exact hqx)
      rwa [hp] at this

/-- **Fewer voters, a level at least as high**: for m ≤ n the electorate scenario for at most m
voters is at a level at least that for at most n voters. -/
theorem electorate_level_le {m n : ℕ} (hmn : m ≤ n) : level (neut n) ≤ level (neut m) :=
  (electorate hmn).level_le (neut n) (neut m) id (fun σ f => by funext v; rfl)

end electorate

end Restriction
