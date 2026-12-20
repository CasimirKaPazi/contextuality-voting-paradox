/-
  From four alternatives on, a local map of the rankings that moves every ranking by at most one step is the identity:
  *Equivariant Obstructions* (`notes/symmetry/equivariant-obstructions.md`), Section 6.5a. `StepsFour.lean` has the
  case of four.

  * `near_id`: the statement for every n ≥ 4, **Lemma 15** for all local maps; that the map is one-to-one is not
    assumed. If ψ exchanges the places p and p + 1 of some ranking, move that ranking to the identity and look at four
    neighbouring places that contain both (`wEmb`, `wRestr`): the retraction onto the face of these four gives a map
    for four alternatives that does not leave the identity in place.
  * `cor12`, `cor12_three`: **Corollary 12**, without a hypothesis. If G has the unit u and t is one step from u, then
    s ↦ G(s, t) is such a map, and it sends u to t.
  * `one_slice`: if for one choice of the others a voter's slice of a local rule is an automorphism, the rule depends
    on this voter only. `thm16`: so a local unanimous rule with one such slice is a dictatorship (**Theorem 16**, from
    the part of Theorem 10 that says that there is such a slice; `ParetoFour.lean` has it for Pareto rules without this).
-/
module

public import Mathlib
public import Symmetry.StepsFour

@[expose] public section

open Finset

namespace Permutohedron

variable {n : ℕ}

/-! ### Four neighbouring places -/

/-- The embedding of the rankings of four alternatives at the places k to k + 3. -/
def wKey (k : ℕ) (s : Rk 4) (x : Fin n) : ℕ :=
  if h : k ≤ x.val ∧ x.val < k + 4 then k + s ⟨x.val - k, by omega⟩ else x.val

lemma wKey_inj (k : ℕ) (s : Rk 4) : Function.Injective (wKey (n := n) k s) := by
  intro x y h
  unfold wKey at h
  have hs : ∀ a : Fin 4, ((s a : Fin 4) : ℕ) < 4 := fun a => (s a).2
  split_ifs at h with hx hy hy
  · have := congrArg Fin.val (s.injective (Fin.ext (by omega : (s ⟨x.val - k, _⟩ : ℕ) = s ⟨y.val - k, _⟩)))
    simp only at this
    exact Fin.ext (by omega)
  · have := hs ⟨x.val - k, by omega⟩; omega
  · have := hs ⟨y.val - k, by omega⟩; omega
  · exact Fin.ext h

noncomputable def wEmb (k : ℕ) (s : Rk 4) : Rk n := rankOf (wKey k s) (wKey_inj k s)

/-- The blocks of the face. -/
def wBlk (k : ℕ) (x : Fin n) : ℕ := if k ≤ x.val ∧ x.val < k + 4 then k else x.val

lemma wEmb_inFace (k : ℕ) (s : Rk 4) : InFace (wBlk k) (wEmb (n := n) k s) := by
  intro x y h
  rw [wEmb, rankOf_lt_iff]
  unfold wBlk at h
  unfold wKey
  have hs : ∀ a : Fin 4, ((s a : Fin 4) : ℕ) < 4 := fun a => (s a).2
  split_ifs at h ⊢ with h1 h2 h2
  · omega
  · have := hs ⟨x.val - k, by omega⟩; omega
  · omega
  · omega

lemma wEmb_one (k : ℕ) : wEmb (n := n) k (1 : Rk 4) = 1 := by
  apply rankOf_eq
  intro x y
  rw [Fin.lt_def]
  unfold wKey
  split_ifs <;> simp <;> omega

lemma wEmb_dist {k : ℕ} (hk : k + 4 ≤ n) (s t : Rk 4) : dist (wEmb (n := n) k s) (wEmb k t) ≤ dist s t := by
  rw [wEmb, wEmb, dist_rankOf]
  unfold dist disagree
  have hs : ∀ (u : Rk 4) (a : Fin 4), ((u a : Fin 4) : ℕ) < 4 := fun u a => (u a).2
  calc (univ.filter fun p : Fin n × Fin n => wKey k s p.1 < wKey k s p.2 ∧ wKey k t p.2 < wKey k t p.1).card
      ≤ ((univ.filter fun p : Fin 4 × Fin 4 => s p.1 < s p.2 ∧ t p.2 < t p.1).image
          fun p => ((⟨k + p.1, by omega⟩ : Fin n), (⟨k + p.2, by omega⟩ : Fin n))).card := by
        apply card_le_card
        intro p hp
        rw [Finset.mem_filter] at hp
        replace hp := hp.2
        simp only [wKey] at hp
        simp only [mem_image, Finset.mem_filter, mem_univ, true_and]
        split_ifs at hp with h1 h2 h2
        · exact ⟨(⟨p.1 - k, by omega⟩, ⟨p.2 - k, by omega⟩),
            ⟨Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hp.1), Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hp.2)⟩,
            Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))⟩
        · have := hs t ⟨p.1 - k, by omega⟩; omega
        · have := hs s ⟨p.2 - k, by omega⟩; omega
        · omega
    _ ≤ _ := card_image_le

/-- The place k + a. -/
def place {k : ℕ} (hk : k + 4 ≤ n) (a : Fin 4) : Fin n := ⟨k + a, by omega⟩

lemma place_inj {k : ℕ} (hk : k + 4 ≤ n) : Function.Injective (place hk) := fun a b h => by
  have := congrArg Fin.val h
  simp only [place] at this
  exact Fin.ext (by omega)

lemma wRestr_inj {k : ℕ} (hk : k + 4 ≤ n) (r : Rk n) : Function.Injective (fun a : Fin 4 => r (place hk a)) :=
  fun _ _ h => place_inj hk (r.injective h)

/-- The relative order of the four. -/
noncomputable def wRestr {k : ℕ} (hk : k + 4 ≤ n) (r : Rk n) : Rk 4 :=
  rankOf (fun a : Fin 4 => r (place hk a)) (wRestr_inj hk r)

lemma wRestr_dist {k : ℕ} (hk : k + 4 ≤ n) (r r' : Rk n) : dist (wRestr hk r) (wRestr hk r') ≤ dist r r' := by
  rw [wRestr, wRestr, dist_rankOf]
  unfold dist disagree
  exact card_le_card_of_injOn (fun p => (place hk p.1, place hk p.2)) (fun p hp => by simpa using hp)
    (fun a _ b _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (place_inj hk h.1) (place_inj hk h.2))

lemma wRestr_emb {k : ℕ} (hk : k + 4 ≤ n) (s : Rk 4) : wRestr hk (wEmb (n := n) k s) = s := by
  apply rankOf_eq
  intro a b
  rw [wEmb, rankOf_lt_iff, Fin.lt_def]
  have e : ∀ c : Fin 4, wKey k s (place hk c) = k + s c := fun c => by
    unfold wKey place
    rw [dite_eq_left (by simp only; omega)]
    congr 3
    exact Fin.ext (by simp)
  rw [e, e]
  omega

/-! ### Maps near the identity -/

/-- **Lemma 15, for all local maps**: for n ≥ 4 the identity is the only local map of the rankings that moves every
ranking by at most one step. -/
theorem near_id (h4 : 4 ≤ n) {ψ : Rk n → Rk n} (hψ : Local1 ψ) (hd : ∀ r, dist r (ψ r) ≤ 1) : ψ = id := by
  funext r
  by_contra hne
  obtain ⟨p, q, hpq, hr⟩ : ∃ p q : Fin n, (q : ℕ) = p + 1 ∧ ψ r = Equiv.swap p q * r := by
    obtain ⟨x, y, h1, h2⟩ := near (r := ψ r) (s := r) (fun h => hne h.symm) (by rw [dist_symm]; exact hd r)
    exact ⟨r x, r y, h1, h2⟩
  -- r moved to the identity
  let χ : Rk n → Rk n := fun s => rename r (ψ (rename r⁻¹ s))
  have hχ : Local1 χ := fun s t h => by
    simp only [χ, dist_rename]
    exact hψ _ _ (by rw [dist_rename]; exact h)
  have hχd : ∀ s, dist s (χ s) ≤ 1 := fun s => by
    have h1 : rename r (rename r⁻¹ s) = s := by simp [rename, mul_assoc]
    have h2 := hd (rename r⁻¹ s)
    rw [← dist_rename r, h1] at h2
    exact h2
  have hχ1 : χ 1 = Equiv.swap p q := by
    have h1 : rename r⁻¹ (1 : Rk n) = r := by simp [rename]
    simp only [χ, h1, hr]
    simp [rename, mul_assoc]
  -- four neighbouring places that contain p and q
  obtain ⟨k, hk, hkp, hkq⟩ : ∃ k, k + 4 ≤ n ∧ k ≤ (p : ℕ) ∧ (q : ℕ) < k + 4 := by
    have := q.2
    rcases le_total ((p : ℕ) + 4) n with h | h
    · exact ⟨p, h, le_rfl, by omega⟩
    · exact ⟨n - 4, by omega, by omega, by omega⟩
  let H : Rk 4 → Rk 4 := fun s => wRestr hk (retract (wBlk k) (χ (wEmb k s)))
  have hH : H 1 = 1 := by
    refine four_fixes (fun s t h => ?_) fun s => ?_
    · exact (wRestr_dist hk _ _).trans ((retract_dist _ _ _).trans (hχ _ _ ((wEmb_dist hk s t).trans h)))
    · calc dist s (H s) = dist (wRestr hk (retract (wBlk k) (wEmb k s))) (H s) := by
            rw [retract_fix _ (wEmb_inFace k s), wRestr_emb]
        _ ≤ 1 := (wRestr_dist hk _ _).trans ((retract_dist _ _ _).trans (hχd _))
  let a : Fin 4 := ⟨p - k, by omega⟩
  let b : Fin 4 := ⟨q - k, by omega⟩
  have ha : place hk a = p := Fin.ext (by simp only [place, a]; omega)
  have hb : place hk b = q := Fin.ext (by simp only [place, b]; omega)
  have h1 : (H 1) a < (H 1) b := by rw [hH]; exact Fin.lt_def.2 (by simp only [a, b, Equiv.Perm.one_apply]; omega)
  simp only [H, wEmb_one, hχ1] at h1
  rw [wRestr, rankOf_lt_iff, ha, hb, retract, rankOf_lt_iff, retKey_lt, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h1
  have e1 : wBlk k p = k := ite_eq_left ⟨hkp, by omega⟩
  have e2 : wBlk k q = k := ite_eq_left ⟨by omega, hkq⟩
  rw [e1, e2] at h1
  rcases h1 with h1 | ⟨-, h1⟩
  · exact lt_irrefl _ h1
  · exact absurd (Fin.lt_def.1 h1) (by omega)

/-! ### Corollary 12 -/

/-- **Corollary 12**: for every n ≥ 4 no local map of two rankings has a unit. -/
theorem cor12 (h4 : 4 ≤ n) (G : Rk n → Rk n → Rk n) (hG : Local2 G) (u : Rk n) : ¬ IsUnit2 G u := by
  rintro ⟨hu1, hu2⟩
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, by omega⟩
  have ht : dist u (Equiv.swap p q * u) = 1 := step_one rfl u
  have h := near_id h4 (ψ := fun s => G s (Equiv.swap p q * u)) (fun s s' h => hG.1 _ _ _ h) fun s => by
    have := hG.2 s u _ ht.le
    rwa [hu1] at this
  have h1 : G u (Equiv.swap p q * u) = u := congrFun h u
  rw [hu2] at h1
  rw [h1, dist_self] at ht
  exact zero_ne_one ht

/-- Corollary 12, second statement: no local rule of three voters on n ≥ 4 alternatives has the slices
F(s, r₀, r₀) = s and F(r₀, s, r₀) = s. -/
theorem cor12_three (h4 : 4 ≤ n) (F : Rk n → Rk n → Rk n → Rk n)
    (hF1 : ∀ s s' t w, dist s s' ≤ 1 → dist (F s t w) (F s' t w) ≤ 1)
    (hF2 : ∀ s t t' w, dist t t' ≤ 1 → dist (F s t w) (F s t' w) ≤ 1) (r₀ : Rk n) :
    ¬ ((∀ s, F s r₀ r₀ = s) ∧ ∀ s, F r₀ s r₀ = s) := by
  rintro ⟨h1, h2⟩
  exact cor12 h4 (fun s t => F s t r₀) ⟨fun s s' t h => hF1 s s' t r₀ h, fun s t t' h => hF2 s t t' r₀ h⟩ r₀ ⟨h1, h2⟩

/-! ### Rules of any number of voters -/

variable {ι : Type*} [DecidableEq ι]

/-- A rule is local if a step of one voter moves the outcome by at most one step. -/
def LocalRule (F : (ι → Rk n) → Rk n) : Prop :=
  ∀ c j t, dist (c j) t ≤ 1 → dist (F c) (F (Function.update c j t)) ≤ 1

/-- The slice of voter `i` at the other voters' rankings in `c`. -/
def slice (F : (ι → Rk n) → Rk n) (i : ι) (c : ι → Rk n) (s : Rk n) : Rk n := F (Function.update c i s)

/-- The inverse of an automorphism is local. -/
lemma auto_dist_le {φ : Rk n → Rk n} (hφ : IsAuto φ) {a b : Rk n} (h : dist (φ a) (φ b) ≤ 1) : dist a b ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [hφ.1.1 (eq_of_dist_zero h0), dist_self]; exact zero_le_one
  · exact ((hφ.2 a b).mp h1).le

/-- If the slice at one context is an automorphism, a step of another voter does not change it. -/
lemma slice_step (h4 : 4 ≤ n) {F : (ι → Rk n) → Rk n} (hloc : LocalRule F) {i : ι} {φ : Rk n → Rk n} (hφ : IsAuto φ)
    {c : ι → Rk n} (hc : slice F i c = φ) {j : ι} (hj : j ≠ i) {t : Rk n} (ht : dist (c j) t ≤ 1) :
    slice F i (Function.update c j t) = φ := by
  let e := Equiv.ofBijective φ hφ.1
  have he : ∀ r, φ (e.symm r) = r := e.apply_symm_apply
  have h := near_id h4 (ψ := fun s => e.symm (slice F i (Function.update c j t) s)) (fun s s' h => ?_) fun s => ?_
  · funext s
    have h1 : e.symm (slice F i (Function.update c j t) s) = s := congrFun h s
    rw [← he (slice F i (Function.update c j t) s), h1]
  · refine auto_dist_le hφ ?_
    rw [he, he]
    have h1 := hloc (Function.update (Function.update c j t) i s) i s' (by rw [Function.update_self]; exact h)
    rwa [Function.update_idem] at h1
  · refine auto_dist_le hφ ?_
    rw [he, ← hc]
    have h1 := hloc (Function.update c i s) j t (by rw [Function.update_of_ne hj]; exact ht)
    rwa [Function.update_comm hj.symm] at h1

/-- **One slice decides**: if for one choice of the others the slice of voter i is an automorphism φ, the outcome is φ
of the ranking of i for every profile. -/
theorem one_slice [Fintype ι] (h4 : 4 ≤ n) {F : (ι → Rk n) → Rk n} (hloc : LocalRule F) (i : ι) (d : ι → Rk n)
    (hd : IsAuto (slice F i d)) (c : ι → Rk n) : F c = slice F i d (c i) := by
  have one : ∀ (e : ι → Rk n) (j : ι) (t : Rk n), slice F i e = slice F i d →
      slice F i (Function.update e j t) = slice F i d := by
    intro e j t he
    by_cases hj : j = i
    · subst hj; rw [← he]; funext s; simp [slice]
    have hpath := connected (e j) t
    induction hpath with
    | refl => rw [Function.update_eq_self]; exact he
    | @tail b' c' _ hst ih =>
      have := slice_step h4 hloc hd ih hj (t := c') (by rw [Function.update_self]; exact hst.le)
      rwa [Function.update_idem] at this
  have key : ∀ S : Finset ι, slice F i (fun j => if j ∈ S then c j else d j) = slice F i d := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S _ ih =>
      have e : (fun k => if k ∈ insert j S then c k else d k) =
          Function.update (fun k => if k ∈ S then c k else d k) j (c j) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [e]
      exact one _ j _ ih
  have h := key univ
  simp only [mem_univ, ite_true] at h
  rw [← h, slice, Function.update_eq_self]

/-- **Theorem 16**, from Theorem 10: a local unanimous rule for which one slice of voter i is an automorphism is the
dictatorship of i, for any number of voters. -/
theorem thm16 [Fintype ι] (h4 : 4 ≤ n) {F : (ι → Rk n) → Rk n} (hloc : LocalRule F) (hun : ∀ r, F (fun _ => r) = r)
    (i : ι) (d : ι → Rk n) (hd : IsAuto (slice F i d)) (c : ι → Rk n) : F c = c i := by
  have h := one_slice h4 hloc i d hd
  rw [h c, ← h fun _ => c i, hun]

end Permutohedron
