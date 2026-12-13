/-
  The reading of the third rule at a wall, *Equality of Voters and Alternatives*
  (`notes/symmetry/equality-of-voters-and-alternatives.md`, Section 8, after Proposition
  15).

  * `again_wall`: at a wall as in Proposition 8 (d), with the sets E₁ and E₂ of its
    two sides (`PfaffianLotteries.Side`), let a voter vote again with a ballot R
    that is invertible among every even set, such as a strict ranking. Then the
    Pfaffian of S at G₀ + εR has one sign for all small ε > 0, and the limit
    `VoteAgain.again` is the endpoint of that side.
  * `one_sign`: a continuous function without zeros near 0 on the right has one
    sign there.
-/

module

public import Mathlib
public import Symmetry.PfaffianLotteries
public import Symmetry.VoteAgain

@[expose] public section

open Finset Filter Topology

namespace WallVote

open ClonesMaximal MaximalLotteries PfaffianLotteries
open VoteAgain (EvenInv again)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A continuous function without zeros on an interval to the right of 0 has one
    sign there. -/
lemma one_sign {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε) ∨ ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < 0 := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hu' : (0 : ℝ) < u := hu
  have hmem : Set.Ioo 0 u ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hu'
  have key : ∀ x ∈ Set.Ioo 0 u, ∀ y ∈ Set.Ioo 0 u, 0 < f x → 0 < f y := by
    intro x hx y hy hfx
    by_contra hfy
    have h1 : (0 : ℝ) ∈ f '' Set.Ioo 0 u :=
      (isPreconnected_Ioo.image f hf.continuousOn).ordConnected.out
        ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨not_lt.1 hfy, hfx.le⟩
    obtain ⟨z, hz, hfz⟩ := h1
    exact hsub hz hfz
  have hm : u / 2 ∈ Set.Ioo 0 u := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hsub hm : f (u / 2) ≠ 0) with h1 | h1
  · right
    filter_upwards [hmem] with y hy
    exact lt_of_le_of_ne (not_lt.1 fun h2 => absurd (key y hy _ hm h2) h1.not_gt) (hsub hy)
  · left
    filter_upwards [hmem] with y hy
    exact key _ hm y hy h1

/-- **The third rule at a wall.** At a wall as in Proposition 8 (d), the limit for a
    voter who votes again with a strict ballot R is the endpoint of the side to
    which the ballot moves the Pfaffian of S; and the ballot moves it to one of the
    sides. -/
theorem again_wall [Nonempty α] {G₀ R : α → α → ℝ} {S : Finset α} (hG₀ : Skew G₀) (hR : Skew R)
    (hinv : EvenInv R) (hS : Even S.card) (hS0 : pfS G₀ S = 0)
    (hne : ∀ T : Finset α, Even T.card → T ≠ S → pfS G₀ T ≠ 0) {E₁ E₂ : Finset α}
    (h₁ : Side G₀ S E₁ 1) (h₂ : Side G₀ S E₂ (-1)) :
    ((∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < pfS (VoteAgain.M G₀ R ε) S) ∧ again G₀ R = pE E₁ G₀) ∨
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ), pfS (VoteAgain.M G₀ R ε) S < 0) ∧ again G₀ R = pE E₂ G₀) := by
  have hcont : Continuous fun ε : ℝ => VoteAgain.M G₀ R ε :=
    continuous_pi fun x => continuous_pi fun y => by unfold VoteAgain.M; fun_prop
  have hlim : Tendsto (fun ε : ℝ => VoteAgain.M G₀ R ε) (𝓝[>] 0) (𝓝 G₀) := by
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have e : VoteAgain.M G₀ R 0 = G₀ := by funext x y; simp [VoteAgain.M]
    rwa [e] at h
  have hinvε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), EvenInv (VoteAgain.M G₀ R ε) := by
    have := VoteAgain.eventually_evenInv (VoteAgain.evenInvP_lin (G := G₀) hinv)
    simpa only [VoteAgain.Mp_lin] using this
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, pfS_empty] at hS0
    exact one_ne_zero hS0
  obtain ⟨z, hz⟩ := hSne
  obtain ⟨x, hx⟩ : (S.erase z).Nonempty := card_pos.1 (odd_erase hS hz).pos
  -- the Pfaffian of S does not vanish once the ballot is added
  have hpf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), pfS (VoteAgain.M G₀ R ε) S ≠ 0 := by
    filter_upwards [hinvε, hlim.eventually (ev_near hne)] with ε hi hn h0
    have hs := VoteAgain.skew_M hG₀ hR ε
    obtain ⟨-, h4, h5, -, -⟩ := vE_spec (odd_erase hS hz)
    have h6 := ker_zero (hi S hS) (z := vE (S.erase z) (VoteAgain.M G₀ R ε))
      (fun y hy => h4 _ y fun h => hy (mem_of_mem_erase h)) (fun y hy => prop8c hs hS h0 hz hy) x
    obtain ⟨s, hs1, h7⟩ := h5 x hx
    rw [h7 _ hs] at h6
    have hT := hn _ (even_erase (odd_erase hS hz) hx)
      fun h => notMem_erase z S (mem_of_mem_erase (h ▸ hz))
    refine sgn_ne hs1 (fun h => ?_) h6
    rw [h, mul_zero] at hT
    exact lt_irrefl _ hT
  have hspec := VoteAgain.again_spec hG₀ hR hinv
  have key : ∀ {E d}, Side G₀ S E d → (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < d * pfS (VoteAgain.M G₀ R ε) S) →
      again G₀ R = pE E G₀ := by
    intro E d hs h
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMaxL (VoteAgain.M G₀ R ε) (pE E (VoteAgain.M G₀ R ε)) := by
      filter_upwards [hlim.eventually hs.near, h] with ε h2 h3
      exact (h2 (VoteAgain.skew_M hG₀ hR ε) h3 _).2 rfl
    exact tendsto_nhds_unique (hspec.2 tendsto_id h1) (hs.cont.comp hlim)
  rcases one_sign ((pfS_cont S).comp hcont) hpf with h | h
  · exact Or.inl ⟨h, key h₁ (h.mono fun ε h => by rw [one_mul]; exact h)⟩
  · exact Or.inr ⟨h, key h₂ (h.mono fun ε h => by
      have h' : pfS (VoteAgain.M G₀ R ε) S < 0 := h
      linarith)⟩

end WallVote
