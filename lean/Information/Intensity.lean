/-
  Propositions 1 and 4 of *Intensities and the Utilitarian Target*
  (`notes/strategy/strategic-information/intensity.md`, Sections 1 and 4).

  * `prop1` (scale is never revealed): a ballot b leads to a lottery `P b`
    over the candidates, with probabilities adding up to one. Its value for
    utilities u is `value u P b`, and b is a best reply when no ballot has a
    larger value (`IsBest`). The best replies for u and for λu + c, λ > 0,
    are the same, since every value becomes λ · value + c.
  * `prop4` (certifying the leader leaves no room for intensities): in the
    frame of `LeaderRank.lean`, a strategic count that certifies the leader
    and, with the size of the electorate, has rank at most m (as for a count
    of totals) gives the same column to two types that prefer the same
    candidates to the leader. By `LeaderRank.prop3_rowspace` every row is a
    combination of the leader's margins and the size. So the ballot of a type
    depends on its utilities only through the set of candidates it prefers
    to the leader, and reveals no intensity. Read the other way: a ballot
    that distinguishes two such types does not certify the leader.

  * Proposition 2 (every count of totals is a normalisation), in the linear
    regime of `StrategicInformation.lean`, where the value of a ballot is
    linear in it. At the belief `Honest.flat` with all ties equally likely
    the honest ballots of `Honest.lean` are best replies (approval, Borda,
    plurality, round ballots: `Honest.prop4_approval`, `prop4_borda`,
    `prop4_plurality`, `prop4_round`); here in addition score voting with
    scores 0 to k, a cube (`prop2_score`), and cumulative voting, a simplex,
    at every belief (`prop2_cumulative`, with `favourite_coef_flat` at the
    symmetric one). That the totals are the sum of the best ballots is the
    definition of a count of totals.
  * Proposition 3 (corners and roundness), in three parts: for a polytope
    with finitely many count vectors every unique best reply is a vertex, so
    there are at most as many such ballots as vertices (`prop3_vertices`,
    from `BallotPolytope.prop2_unique`), and the directions with a given
    unique best reply form an open set (`prop3_inside`); on a ball the best ballot is unique
    and proportional to c, so it reveals the direction (`prop3_round`); with
    three candidates a method with finitely many ballots gives the same
    ballot to two mean-zero vectors that are not positive multiples of each
    other (`prop3_finite`). With two candidates the mean-zero vectors have
    only two directions, and plurality tells them apart. Not here: the
    statement for other convex sets, that the direction is revealed exactly
    where the boundary has no corners; with a corner taken as a point that is
    furthest in two directions it says no more than the definition.
-/

module

public import Mathlib
public import Information.LeaderRank
public import Information.Honest
public import Information.BallotPolytope

@[expose] public section

open Finset

namespace Intensity

/-! ### Proposition 1 -/

section Scale

variable {Bal X : Type} [Fintype X]

/-- The expected utility of a ballot. -/
def value (u : X → ℝ) (P : Bal → X → ℝ) (b : Bal) : ℝ := ∑ x, u x * P b x

/-- b is a best reply: no ballot has a larger value. -/
def IsBest (u : X → ℝ) (P : Bal → X → ℝ) (b : Bal) : Prop := ∀ b', value u P b' ≤ value u P b

lemma value_affine (u : X → ℝ) (P : Bal → X → ℝ) (hP : ∀ b, ∑ x, P b x = 1) (l c : ℝ) (b : Bal) :
    value (fun x => l * u x + c) P b = l * value u P b + c := by
  simp only [value, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hP, mul_one]

/-- **Proposition 1.** Best replies are the same for u and for λu + c. -/
theorem prop1 (u : X → ℝ) (P : Bal → X → ℝ) (hP : ∀ b, ∑ x, P b x = 1) {l : ℝ} (hl : 0 < l)
    (c : ℝ) (b : Bal) : IsBest (fun x => l * u x + c) P b ↔ IsBest u P b := by
  unfold IsBest
  simp only [value_affine u P hP]
  constructor
  · intro h b'
    exact le_of_mul_le_mul_left (by linarith [h b']) hl
  · intro h b'
    have := mul_le_mul_of_nonneg_left (h b') hl.le
    linarith

end Scale

/-! ### Proposition 4 -/

section Leader

open StrategicCount Certification LeaderRank

variable {m : ℕ} {T ι : Type*} [Fintype T] [Fintype ι] [DecidableEq ι] [DecidableEq T]
  (ρ : T → Equiv.Perm (Fin m))

/-- **Proposition 4.** A count that certifies the leader and has, with the
    size, rank at most m gives the same column to two types that prefer the
    same candidates to the leader. -/
theorem prop4 (hρ : Function.Surjective ρ) (M : Matrix ι T ℤ) (a : Fin m)
    (hC : Certifies M (fun (e : {x // x ≠ a}) t => sgn (ρ t) a e))
    (hr : (qM (withSize M)).rank ≤ m) {t t' : T}
    (hS : ∀ x, x ≠ a → (ρ t a < ρ t x ↔ ρ t' a < ρ t' x)) (i : ι) : M i t = M i t' := by
  have hmem : (qM (withSize M)).row (some i) ∈
      Submodule.span ℚ (Set.range (leaderRow ρ a)) := by
    rw [← prop3_rowspace ρ hρ M a hC hr]
    exact Submodule.subset_span ⟨some i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  have key : ∀ j, leaderRow ρ a j t = leaderRow ρ a j t' := by
    intro j
    cases j with
    | none => rfl
    | some e => simp only [leaderRow, sgn, hS e.val e.2]
  have e : (qM (withSize M)).row (some i) t = (qM (withSize M)).row (some i) t' := by
    rw [← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, key]
  simpa [qM, withSize, Matrix.row] using e

end Leader


/-! ### Proposition 2: every count of totals is a normalisation

Approval, Borda, plurality and round ballots at the symmetric belief are
`Honest.prop4_approval`, `Honest.prop4_borda`, `Honest.prop4_plurality` and
`Honest.prop4_round`. Here: score voting with scores 0 to k, and cumulative voting. -/

section Prop2

open StrategicInformation Honest

variable {Y : Type*} [Fintype Y]


lemma val_smul (p : Y → Y → ℝ) (u s : Y → ℝ) (k : ℝ) :
    val p u (fun x => k * s x) = k * val p u s := by
  simp only [StrategicInformation.val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Proposition 2, score voting with scores 0 to k (a cube): k times the honest approval ballot
    is a best reply at the symmetric belief. -/
theorem prop2_score (u s : Y → ℝ) {k : ℝ} (hk : 0 < k) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ k) :
    val flat u s ≤
      val flat u (fun x => k * if (∑ y, u y) / Fintype.card Y < u x then 1 else 0) := by
  have h := prop4_approval u (fun x => s x / k) (fun x => ⟨div_nonneg (hs x).1 hk.le,
    (div_le_one hk).mpr (hs x).2⟩)
  rw [val_smul]
  have he : s = fun x => k * (s x / k) := by funext x; field_simp
  rw [he, val_smul]
  exact mul_le_mul_of_nonneg_left h hk.le

/-- Proposition 2, cumulative voting (a simplex: non-negative scores with a fixed sum T):
    all of T on a favourite is a best reply at every belief. -/
theorem prop2_cumulative [DecidableEq Y] (p : Y → Y → ℝ) (hp : ∀ x y, p x y = p y x)
    (u s : Y → ℝ) {T : ℝ} (hs0 : ∀ x, 0 ≤ s x) (hsT : ∑ x, s x = T) {f : Y}
    (hf : ∀ y, coef p u y ≤ coef p u f) :
    val p u s ≤ val p u (fun x => T * if x = f then 1 else 0) := by
  rw [val_smul, val_single p hp, val_eq p hp]
  have : ∑ x, s x * coef p u x ≤ ∑ x, s x * coef p u f :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hs0 x)
  rw [← Finset.sum_mul, hsT] at this
  linarith

/-- At the symmetric belief the best candidates for cumulative voting are the favourites. -/
theorem favourite_coef_flat (u : Y → ℝ) {f : Y} (hf : ∀ y, u y ≤ u f) (y : Y) :
    coef flat u y ≤ coef flat u f := by
  rw [coef_flat, coef_flat]
  have : (0 : ℝ) ≤ Fintype.card Y := by positivity
  nlinarith [hf y]

end Prop2

/-! ### Proposition 3: corners and roundness -/

section Prop3

variable {Y : Type*} [Fintype Y]


/-- A polytope with finitely many count vectors: every unique best reply is a vertex, so the
    ballots that are unique best replies are among the vertices, at most as many as the count
    vectors. -/
theorem prop3_vertices {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Finset E) :
    {s | ∃ g : E →ₗ[ℝ] ℝ, BallotPolytope.IsUniqueMax g S s} ⊆
      (S : Set E) ∩ Set.extremePoints ℝ (convexHull ℝ (S : Set E)) := by
  rintro s ⟨g, hg⟩
  exact ⟨hg.1, BallotPolytope.prop2_unique hg⟩

/-- **At a vertex the cone has an inside**: if the ballot s is the unique best reply for the direction c,
    it is the unique best reply for every direction near c. So a method with finitely many ballots does
    not tell c from its neighbours, wherever the best reply is unique. -/
theorem prop3_inside {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset E}
    {s c : E} (hs : ∀ t ∈ S, t ≠ s → inner ℝ t c < inner ℝ s c) :
    ∃ ε > 0, ∀ c', ‖c' - c‖ < ε → ∀ t ∈ S, t ≠ s → inner ℝ t c' < inner ℝ s c' := by
  classical
  have h : ∀ᶠ c' in nhds c, ∀ t ∈ S.erase s, inner ℝ t c' < inner ℝ s c' := by
    refine (Filter.eventually_all_finset _).2 fun t ht => ?_
    have h1 : Continuous fun c' : E => (inner ℝ t c' : ℝ) := by fun_prop
    have h2 : Continuous fun c' : E => (inner ℝ s c' : ℝ) := by fun_prop
    exact h1.continuousAt.eventually_lt h2.continuousAt
      (hs t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε, hε, fun c' hc' t ht hts =>
    hb (by rwa [dist_eq_norm]) t (Finset.mem_erase.2 ⟨hts, ht⟩)⟩

/-- Round ballots reveal the direction: on the sphere of radius r, the best ballot for c ≠ 0 is
    unique and is r c / ‖c‖. -/
theorem prop3_round {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}
    (hr : 0 < r) {c : E} (hc : c ≠ 0) (s : E) (hs : ‖s‖ = r) :
    inner ℝ s c ≤ inner ℝ ((r / ‖c‖) • c) c ∧
      (inner ℝ s c = inner ℝ ((r / ‖c‖) • c) c → s = (r / ‖c‖) • c) := by
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hval : inner ℝ ((r / ‖c‖) • c) c = r * ‖c‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [hval]
  refine ⟨?_, fun h => ?_⟩
  · calc inner ℝ s c ≤ ‖s‖ * ‖c‖ := real_inner_le_norm s c
      _ = r * ‖c‖ := by rw [hs]
  · have h' : inner ℝ s c = ‖s‖ * ‖c‖ := by rw [hs]; exact h
    have := (inner_eq_norm_mul_iff_real).mp h'
    rw [hs] at this
    have hc' : ‖c‖ ≠ 0 := hcn.ne'
    calc s = (1 / ‖c‖) • (‖c‖ • s) := by rw [smul_smul]; field_simp; simp
      _ = (r / ‖c‖) • c := by rw [this, smul_smul]; congr 1; field_simp

/-- With three candidates, mean-zero utility vectors have infinitely many directions, so a method
    with finitely many ballots does not reveal the direction: two vectors that are not positive
    multiples of each other get the same ballot. -/
theorem prop3_finite [DecidableEq Y] {B : Type*} [Finite B] (N : (Y → ℝ) → B) {x y z : Y}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ c c' : Y → ℝ, ∑ w, c w = 0 ∧ ∑ w, c' w = 0 ∧ N c = N c' ∧
      ∀ l : ℝ, 0 < l → c' ≠ l • c := by
  let v : ℝ → Y → ℝ := fun t w => (if w = x then 1 else 0) + t * (if w = y then 1 else 0)
    - (1 + t) * (if w = z then 1 else 0)
  have : Infinite ℝ := inferInstance
  obtain ⟨t, t', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t => N (v t))
  refine ⟨v t, v t', ?_, ?_, heq, fun l hl h => hne ?_⟩
  · simp [v, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  · simp [v, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  · have hx := congrFun h x
    have hy := congrFun h y
    simp [v, hxy, hxz, hyz, hxy.symm] at hx hy
    subst hx
    simp at hy
    linarith

end Prop3

end Intensity
