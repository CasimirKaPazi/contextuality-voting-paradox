/-
  Two voters: *Equivariant Obstructions* (`notes/symmetry/equivariant-obstructions.md`), Section 6.5a,
  Proposition 14. For every number of alternatives from four on, every local unanimous rule of two voters is a
  dictatorship, given the case of four alternatives, which the note computes (`prop14`, with that case as a
  hypothesis).

  * `core`: let n ≥ 4, let F be local and unanimous, and let F(s, t) = s whenever s and t have the same first or
    the same last alternative. Then F(s, t) = s always. This replaces steps 4 to 7 of the note by a shorter
    argument.
    If F(s, t) is one step from s, then comparing with s after moving the first of t to the top, and with s after
    moving the last of t to the bottom, shows that the pair exchanged is (b, a), with a the first and b the last
    of t and b directly above a in s (`pinned`). At a counterexample with s and t as near as possible this is so.
    Take the alternative c next to the pair and put it between b and a; this is a ranking x, one step from s.
    Some step of t towards x gives a ranking t' whose last is not directly above its first in x (`good_step`,
    where four alternatives are needed), so F(x, t') = x, and then F(x, t) = x. But F(s, t) is two steps from x.
  * `same_top`, `same_bot`: step 3 of the note.
  * `facet`: step 1. On the rankings with x first, and on those with x last, one voter decides the order of the
    others, by the statement for one alternative fewer.
  * `clash`: step 2. The facets "x first" and "y last" have the same dictator, since they share two rankings that
    differ on a pair.
-/
module

public import Mathlib
public import Symmetry.Permutohedron

@[expose] public section

open Finset

namespace Permutohedron

variable {n : ℕ}

/-! ### Distances -/

lemma dist_self (r : Rk n) : dist r r = 0 := by
  unfold dist disagree
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro p - ⟨h1, h2⟩
  exact lt_asymm h1 h2

lemma dist_triangle (r s t : Rk n) : dist r t ≤ dist r s + dist s t := by
  unfold dist disagree
  refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
  rw [mem_union, Finset.mem_filter, Finset.mem_filter]
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
  have hne : p.1 ≠ p.2 := fun e => by rw [e] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne (s.injective.ne hne) with h | h
  · exact Or.inr ⟨mem_univ _, h, h2⟩
  · exact Or.inl ⟨mem_univ _, h1, h⟩

lemma ext_lt {r s : Rk n} (h : ∀ y z, r y < r z → s y < s z) : r = s := by
  by_contra hne
  obtain ⟨x, y, hxy, hs⟩ := exists_adjacent hne
  exact lt_asymm hs (h x y (Fin.lt_def.2 (by omega)))

/-- A local map does not increase distances. -/
lemma lip {f : Rk n → Rk n} (hf : Local1 f) (r s : Rk n) : dist (f r) (f s) ≤ dist r s := by
  induction h : dist r s using Nat.strong_induction_on generalizing r with
  | _ k ih =>
    by_cases hrs : r = s
    · rw [hrs, dist_self]; exact Nat.zero_le _
    · obtain ⟨x, y, hxy, hs⟩ := exists_adjacent hrs
      obtain ⟨h1, h2⟩ := step_towards hxy hs
      have h3 := ih (dist (Equiv.swap (r x) (r y) * r) s) (by omega) _ rfl
      have h4 := hf _ _ h1.le
      have h5 := dist_triangle (f r) (f (Equiv.swap (r x) (r y) * r)) (f s)
      omega

/-- One step away from the order that z has, the distance to z grows. -/
lemma step_away {r z : Rk n} {x y : Fin n} (hxy : (r y : ℕ) = r x + 1) (hz : z x < z y) :
    dist (Equiv.swap (r x) (r y) * r) z = dist r z + 1 := by
  set r' := Equiv.swap (r x) (r y) * r with hr'
  have e1 : r' x = r y := by simp [hr']
  have e2 : r' y = r x := by simp [hr']
  have h := (step_towards (r := r') (s := z) (x := y) (y := x) (by rw [e1, e2]; exact hxy) hz).2
  have e3 : Equiv.swap (r' y) (r' x) * r' = r := by
    rw [e1, e2, hr', ← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [e3] at h
  exact h.symm

/-- A ranking one step away is the ranking with two neighbours exchanged. -/
lemma near {r s : Rk n} (hne : s ≠ r) (h : dist r s ≤ 1) :
    ∃ p q, (s q : ℕ) = s p + 1 ∧ r = Equiv.swap (s p) (s q) * s := by
  obtain ⟨p, q, hpq, hr⟩ := exists_adjacent hne
  have h1 := (step_towards hpq hr).2
  rw [dist_symm s r] at h1
  exact ⟨p, q, hpq, (eq_of_dist_zero (by omega)).symm⟩

/-! ### First and last -/

/-- a is first. -/
def IsTop (r : Rk n) (a : Fin n) : Prop := ∀ z, z ≠ a → r a < r z

/-- b is last. -/
def IsBot (r : Rk n) (b : Fin n) : Prop := ∀ z, z ≠ b → r z < r b

lemma top_unique {r : Rk n} {a a' : Fin n} (h : IsTop r a) (h' : IsTop r a') : a' = a := by
  by_contra hne
  exact lt_asymm (h a' hne) (h' a (Ne.symm hne))

lemma bot_unique {r : Rk n} {b b' : Fin n} (h : IsBot r b) (h' : IsBot r b') : b' = b := by
  by_contra hne
  exact lt_asymm (h b' hne) (h' b (Ne.symm hne))

lemma exists_top (hn : 0 < n) (r : Rk n) : ∃ a, IsTop r a := by
  refine ⟨r.symm ⟨0, hn⟩, fun z hz => ?_⟩
  rw [Equiv.apply_symm_apply, Fin.lt_def]
  refine Nat.pos_of_ne_zero fun h => hz ?_
  rw [Equiv.eq_symm_apply]; exact Fin.ext h

lemma exists_bot (hn : 0 < n) (r : Rk n) : ∃ b, IsBot r b := by
  refine ⟨r.symm ⟨n - 1, by omega⟩, fun z hz => ?_⟩
  rw [Equiv.apply_symm_apply, Fin.lt_def]
  have h1 : (r z : ℕ) ≠ n - 1 := fun h => hz (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
  have := (r z).2
  change (r z : ℕ) < n - 1
  omega

lemma topKey_inj (r : Rk n) (a : Fin n) :
    Function.Injective fun z => if z = a then 0 else (r z : ℕ) + 1 := fun y z h => by
  dsimp only at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact r.injective (Fin.ext (by omega))

lemma botKey_inj (r : Rk n) (b : Fin n) :
    Function.Injective fun z => if z = b then n else (r z : ℕ) := fun y z h => by
  have h3 := (r y).2
  have h4 := (r z).2
  dsimp only at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · omega
  · omega
  · exact r.injective (Fin.ext h)

/-- r with a moved to the top. -/
noncomputable def toTop (r : Rk n) (a : Fin n) : Rk n := rankOf _ (topKey_inj r a)

/-- r with b moved to the bottom. -/
noncomputable def toBot (r : Rk n) (b : Fin n) : Rk n := rankOf _ (botKey_inj r b)

lemma toTop_top (r : Rk n) (a : Fin n) : IsTop (toTop r a) a := fun z hz => by
  unfold toTop; rw [rankOf_lt_iff, ite_eq_left rfl, ite_eq_right hz]; omega

lemma toBot_bot (r : Rk n) (b : Fin n) : IsBot (toBot r b) b := fun z hz => by
  unfold toBot; rw [rankOf_lt_iff, ite_eq_left rfl, ite_eq_right hz]; exact (r z).2

/-- **The pair exchanged.** If f leaves every ranking in place that has the first or the last alternative of t in
common with t, and moves s by one step, then the last of t is directly above the first of t in s, and these two
are exchanged. -/
lemma pinned {f : Rk n → Rk n} (hf : Local1 f) {a b : Fin n} (hA : ∀ z, IsTop z a → f z = z)
    (hB : ∀ z, IsBot z b → f z = z) {s : Rk n} (hne : f s ≠ s) (h1 : dist (f s) s ≤ 1) :
    (s a : ℕ) = s b + 1 ∧ f s = Equiv.swap (s b) (s a) * s := by
  obtain ⟨p, q, hpq, he⟩ := near (Ne.symm hne) h1
  have key : ∀ z, f z = z → ¬ z p < z q := fun z hz hlt => by
    have h2 := lip hf s z
    rw [hz, he, step_away hpq hlt] at h2
    omega
  have hq : q = a := by
    by_contra hq
    refine key _ (hA _ (toTop_top s a)) ?_
    unfold toTop
    rw [rankOf_lt_iff, ite_eq_right hq]
    split_ifs <;> omega
  have hp : p = b := by
    by_contra hp
    refine key _ (hB _ (toBot_bot s b)) ?_
    unfold toBot
    rw [rankOf_lt_iff, ite_eq_right hp]
    have := (s p).2
    split_ifs <;> omega
  subst hq; subst hp
  exact ⟨hpq, he⟩

/-- Between two alternatives that x orders the other way, t has neighbours that x orders the other way. -/
lemma chain {t x : Rk n} {u v : Fin n} (h1 : t u < t v) (h2 : x v < x u) :
    ∃ p q, (t q : ℕ) = t p + 1 ∧ t u ≤ t p ∧ t q ≤ t v ∧ x q < x p := by
  induction h : (t v : ℕ) - t u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    have h1' := Fin.lt_def.1 h1
    have hv := (t v).2
    let w := t.symm ⟨(t u : ℕ) + 1, by omega⟩
    have hw : (t w : ℕ) = t u + 1 := by simp [w]
    by_cases hxw : x w < x u
    · exact ⟨u, w, hw, le_rfl, Fin.le_def.2 (by omega), hxw⟩
    · have hvw : x v < x w := h2.trans_le (not_lt.1 hxw)
      have hne : (t w : ℕ) ≠ t v := fun e => by
        rw [t.injective (Fin.ext e)] at hvw; exact lt_irrefl _ hvw
      obtain ⟨p, q, e1, e2, e3, e4⟩ := ih _ (by omega) (Fin.lt_def.2 (by omega)) hvw rfl
      exact ⟨p, q, e1, Fin.le_def.2 (by have := Fin.le_def.1 e2; omega), e3, e4⟩

lemma swap_top {t : Rk n} {a p q : Fin n} (ha : IsTop t a) (hp : p ≠ a) (hq : q ≠ a) :
    IsTop (Equiv.swap (t p) (t q) * t) a := fun z hz => by
  have e : (Equiv.swap (t p) (t q) * t) a = t a := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (t.injective.ne hp.symm) (t.injective.ne hq.symm)]
  rw [e, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs
  exacts [ha q hq, ha p hp, ha z hz]

lemma swap_bot {t : Rk n} {b p q : Fin n} (hb : IsBot t b) (hp : p ≠ b) (hq : q ≠ b) :
    IsBot (Equiv.swap (t p) (t q) * t) b := fun z hz => by
  have e : (Equiv.swap (t p) (t q) * t) b = t b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (t.injective.ne hp.symm) (t.injective.ne hq.symm)]
  rw [e, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs
  exacts [hb q hq, hb p hp, hb z hz]

/-- **A good step.** If a is first and b last in t and x has b, c, a in a row, then some step of t towards x gives
a ranking whose last is not directly above its first in x. -/
lemma good_step (h4 : 4 ≤ n) {t x : Rk n} {a b c : Fin n} (ha : IsTop t a) (hb : IsBot t b)
    (h1 : (x c : ℕ) = x b + 1) (h2 : (x a : ℕ) = x c + 1) :
    ∃ p q, (t q : ℕ) = t p + 1 ∧ x q < x p ∧ ∀ a' b', IsTop (Equiv.swap (t p) (t q) * t) a' →
      IsBot (Equiv.swap (t p) (t q) * t) b' → (x a' : ℕ) ≠ x b' + 1 := by
  have hcb : c ≠ b := fun e => by rw [e] at h1; omega
  have hac : a ≠ c := fun e => by rw [e] at h2; omega
  have inj : ∀ {y z : Fin n}, (x y : ℕ) = x z → y = z := fun h => x.injective (Fin.ext h)
  obtain ⟨p, q, e1, e2, e3, e4⟩ := chain (hb c hcb) (Fin.lt_def.2 (by omega) : x b < x c)
  have hta := Fin.lt_def.1 (ha c hac.symm)
  have e2' := Fin.le_def.1 e2
  have hpa : p ≠ a := fun e => by rw [e] at e2'; omega
  have hqa : q ≠ a := fun e => by rw [e] at e1; omega
  have hpb : p ≠ b := fun e => by rw [e] at e1; have := Fin.le_def.1 e3; omega
  by_cases hqb : q = b
  · by_cases hpc : p = c
    · -- c is directly above b in t
      subst hpc; subst hqb
      obtain ⟨p', q', f1, f2, f3, f4⟩ := chain (ha p hac.symm) (Fin.lt_def.2 (by omega) : x p < x a)
      have f3' := Fin.le_def.1 f3
      have hp'b : p' ≠ q := fun e => by rw [e] at f1; omega
      have hq'b : q' ≠ q := fun e => by rw [e] at f3'; omega
      refine ⟨p', q', f1, f4, fun a' b' ha' hb' => ?_⟩
      rw [bot_unique (swap_bot hb hp'b hq'b) hb']
      by_cases hp'a : p' = a
      · subst hp'a
        have hq' : IsTop (Equiv.swap (t p') (t q') * t) q' := fun z hz => by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_def]
          split_ifs with g1 g2
          · exact Fin.lt_def.2 (by omega)
          · exact absurd (t.injective g2) hz
          · exact ha z fun e => g1 (by rw [e])
        rw [top_unique hq' ha']
        intro h
        have hq'p : q' = p := inj (by omega)
        subst hq'p
        -- then t has three places only
        obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card
          (s := ({p', q', q} : Finset (Fin n))) (t := univ)
          (by rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_le_three (by omega))
        simp only [mem_insert, mem_singleton, not_or] at hw
        have g1 := Fin.lt_def.1 (ha w hw.1)
        have g2 := Fin.lt_def.1 (hb w hw.2.2)
        have g3 : (t w : ℕ) ≠ t q' := fun e => hw.2.1 (t.injective (Fin.ext e))
        omega
      · have hq'a : q' ≠ a := fun e => by rw [e] at f1; have := Fin.le_def.1 f2; omega
        rw [top_unique (swap_top ha hp'a hq'a) ha']
        omega
    · subst hqb
      refine ⟨p, q, e1, e4, fun a' b' ha' hb' => ?_⟩
      have hp' : IsBot (Equiv.swap (t p) (t q) * t) p := fun z hz => by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_def]
        split_ifs with g1 g2
        · exact absurd (t.injective g1) hz
        · exact Fin.lt_def.2 (by omega)
        · exact hb z fun e => g2 (by rw [e])
      rw [top_unique (swap_top ha hpa hqa) ha', bot_unique hp' hb']
      intro h
      exact hpc (inj (by omega))
  · refine ⟨p, q, e1, e4, fun a' b' ha' hb' => ?_⟩
    rw [top_unique (swap_top ha hpa hqa) ha', bot_unique (swap_bot hb hpb hqb) hb']
    omega

/-- **The core**, in place of steps 4 to 7 of the note. -/
theorem core (h4 : 4 ≤ n) {F : Rk n → Rk n → Rk n} (hF : Local2 F) (hu : ∀ r, F r r = r)
    (hA : ∀ s t a, IsTop s a → IsTop t a → F s t = s) (hB : ∀ s t b, IsBot s b → IsBot t b → F s t = s)
    (s t : Rk n) : F s t = s := by
  have hn : 0 < n := by omega
  induction hd : dist s t using Nat.strong_induction_on generalizing s t with
  | _ d ih =>
  -- one step from a pair at which the rule gives s
  have pin : ∀ {s t : Rk n} {a b : Fin n}, IsTop t a → IsBot t b → dist (F s t) s ≤ 1 → F s t ≠ s →
      (s a : ℕ) = s b + 1 ∧ F s t = Equiv.swap (s b) (s a) * s := fun {s t a b} ha hb h1 hne =>
    pinned (f := fun s => F s t) (fun r r' h => hF.1 r r' t h) (fun z hz => hA z t a hz ha)
      (fun z hz => hB z t b hz hb) hne h1
  have close : ∀ s t : Rk n, dist s t ≤ d → dist (F s t) s ≤ 1 := fun s t h => by
    by_cases hst : t = s
    · rw [hst, hu, dist_self]; exact Nat.zero_le _
    · obtain ⟨x, y, hxy, hs⟩ := exists_adjacent hst
      obtain ⟨h1, h2⟩ := step_towards hxy hs
      rw [dist_symm _ s, dist_symm t s] at h2
      have h3 := ih (dist s (Equiv.swap (t x) (t y) * t)) (by omega) s _ rfl
      have h4 := hF.2 s t _ h1.le
      rwa [h3] at h4
  by_contra hne
  obtain ⟨a, ha⟩ := exists_top hn t
  obtain ⟨b, hb⟩ := exists_bot hn t
  obtain ⟨hab, he⟩ := pin ha hb (close s t hd.le) hne
  have hba : b ≠ a := fun e => by rw [e] at hab; omega
  -- the ranking x, with c between b and a
  obtain ⟨x, c, hsx, h1, h2, hxF⟩ : ∃ (x : Rk n) (c : Fin n), dist s x ≤ 1 ∧ (x c : ℕ) = x b + 1 ∧
      (x a : ℕ) = x c + 1 ∧ 2 ≤ dist x (F s t) := by
    have step1 : ∀ {p q : Fin n}, (s q : ℕ) = s p + 1 → dist s (Equiv.swap (s p) (s q) * s) ≤ 1 := by
      intro p q hpq
      have h := step_away (z := s) hpq (Fin.lt_def.2 (by omega))
      rw [dist_self] at h
      rw [dist_symm]; omega
    have Fa : F s t a = s b := by rw [he]; simp
    have Fb : F s t b = s a := by rw [he]; simp
    by_cases hb0 : (s b : ℕ) = 0
    · let c := s.symm ⟨(s a : ℕ) + 1, by omega⟩
      have hc : (s c : ℕ) = s a + 1 := by simp [c]
      have hcb : c ≠ b := fun e => by rw [e] at hc; omega
      have hca : c ≠ a := fun e => by rw [e] at hc; omega
      have Fc : F s t c = s c := by
        rw [he, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (s.injective.ne hcb) (s.injective.ne hca)]
      have xa : (Equiv.swap (s a) (s c) * s) a = s c := by simp
      have xc : (Equiv.swap (s a) (s c) * s) c = s a := by simp
      have xb : (Equiv.swap (s a) (s c) * s) b = s b := by
        rw [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (s.injective.ne hba) (s.injective.ne hcb.symm)]
      refine ⟨_, c, step1 hc, by rw [xc, xb]; exact hab, by rw [xa, xc]; exact hc, ?_⟩
      refine two_le_of_pairs (p := (b, a)) (q := (c, a)) ?_ ?_ fun e => hcb (Prod.ext_iff.1 e).1.symm
      · refine Finset.mem_filter.2 ⟨mem_univ _, ?_, ?_⟩ <;> dsimp only
        · rw [xa, xb]; exact Fin.lt_def.2 (by omega)
        · rw [Fa, Fb]; exact Fin.lt_def.2 (by omega)
      · refine Finset.mem_filter.2 ⟨mem_univ _, ?_, ?_⟩ <;> dsimp only
        · rw [xa, xc]; exact Fin.lt_def.2 (by omega)
        · rw [Fa, Fc]; exact Fin.lt_def.2 (by omega)
    · have hbn := (s b).2
      let c := s.symm ⟨(s b : ℕ) - 1, by omega⟩
      have hc : (s b : ℕ) = s c + 1 := by simp [c]; omega
      have hcb : c ≠ b := fun e => by rw [e] at hc; omega
      have hca : c ≠ a := fun e => by rw [e] at hc; omega
      have Fc : F s t c = s c := by
        rw [he, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (s.injective.ne hcb) (s.injective.ne hca)]
      have xb : (Equiv.swap (s c) (s b) * s) b = s c := by simp
      have xc : (Equiv.swap (s c) (s b) * s) c = s b := by simp
      have xa : (Equiv.swap (s c) (s b) * s) a = s a := by
        rw [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (s.injective.ne hca.symm) (s.injective.ne hba.symm)]
      refine ⟨_, c, step1 hc, by rw [xc, xb]; exact hc, by rw [xa, xc]; exact hab, ?_⟩
      refine two_le_of_pairs (p := (b, a)) (q := (b, c)) ?_ ?_ fun e => hca (Prod.ext_iff.1 e).2.symm
      · refine Finset.mem_filter.2 ⟨mem_univ _, ?_, ?_⟩ <;> dsimp only
        · rw [xa, xb]; exact Fin.lt_def.2 (by omega)
        · rw [Fa, Fb]; exact Fin.lt_def.2 (by omega)
      · refine Finset.mem_filter.2 ⟨mem_univ _, ?_, ?_⟩ <;> dsimp only
        · rw [xb, xc]; exact Fin.lt_def.2 (by omega)
        · rw [Fb, Fc]; exact Fin.lt_def.2 (by omega)
  -- a step of t towards x after which x is kept
  obtain ⟨p, q, hpq, hx, hgood⟩ := good_step h4 ha hb h1 h2
  obtain ⟨g1, g2⟩ := step_towards hpq hx
  set t' := Equiv.swap (t p) (t q) * t
  have g3 := dist_triangle x s t
  rw [dist_symm t' x, dist_symm t x] at g2
  rw [dist_symm x s] at g3
  have ht' : F x t' = x := by
    by_contra hne'
    obtain ⟨a', ha'⟩ := exists_top hn t'
    obtain ⟨b', hb'⟩ := exists_bot hn t'
    exact hgood a' b' ha' hb' (pin ha' hb' (close x t' (by omega)) hne').1
  have hxt : F x t = x := by
    by_contra hne'
    have g4 := hF.2 x t t' g1.le
    rw [ht'] at g4
    have := (pin ha hb g4 hne').1
    omega
  have g5 := hF.1 x s t (by rw [dist_symm]; exact hsx)
  rw [hxt] at g5
  omega

/-! ### Step 3: a common first or last alternative -/

lemma same_top {G s t : Rk n} {x : Fin n} (hs : IsTop s x) (ht : IsTop t x)
    (ho : ∀ y z, y ≠ x → z ≠ x → (G y < G z ↔ s y < s z)) (hd : dist G t ≤ dist s t) : G = s := by
  have sub : (univ.filter fun p : Fin n × Fin n => s p.1 < s p.2 ∧ t p.2 < t p.1) ⊆
      univ.filter fun p : Fin n × Fin n => G p.1 < G p.2 ∧ t p.2 < t p.1 := fun p hp => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
    have hy : p.1 ≠ x := fun e => by
      rw [e] at h1 h2; exact lt_asymm h2 (ht _ fun e' => by rw [e'] at h1; exact lt_irrefl _ h1)
    have hz : p.2 ≠ x := fun e => by rw [e] at h1; exact lt_asymm h1 (hs _ hy)
    exact Finset.mem_filter.2 ⟨mem_univ _, (ho _ _ hy hz).2 h1, h2⟩
  have hG : IsTop G x := fun w hw => by
    by_contra h
    have h' : G w < G x := lt_of_le_of_ne (not_lt.1 h) (G.injective.ne hw)
    refine absurd hd (not_le.2 (card_lt_card (ssubset_iff_of_subset sub |>.2 ⟨(w, x), ?_, ?_⟩)))
    · exact Finset.mem_filter.2 ⟨mem_univ _, h', ht w hw⟩
    · intro hm; exact lt_asymm (Finset.mem_filter.1 hm).2.1 (hs w hw)
  refine ext_lt fun y z h => ?_
  by_cases hy : y = x
  · subst hy; exact hs z fun e => by rw [e] at h; exact lt_irrefl _ h
  · by_cases hz : z = x
    · subst hz; exact absurd h (lt_asymm (hG y hy))
    · exact (ho y z hy hz).1 h

lemma same_bot {G s t : Rk n} {x : Fin n} (hs : IsBot s x) (ht : IsBot t x)
    (ho : ∀ y z, y ≠ x → z ≠ x → (G y < G z ↔ s y < s z)) (hd : dist G t ≤ dist s t) : G = s := by
  have sub : (univ.filter fun p : Fin n × Fin n => s p.1 < s p.2 ∧ t p.2 < t p.1) ⊆
      univ.filter fun p : Fin n × Fin n => G p.1 < G p.2 ∧ t p.2 < t p.1 := fun p hp => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
    have hz : p.2 ≠ x := fun e => by
      rw [e] at h1 h2; exact lt_asymm h2 (ht _ fun e' => by rw [e'] at h1; exact lt_irrefl _ h1)
    have hy : p.1 ≠ x := fun e => by rw [e] at h1; exact lt_asymm h1 (hs _ hz)
    exact Finset.mem_filter.2 ⟨mem_univ _, (ho _ _ hy hz).2 h1, h2⟩
  have hG : IsBot G x := fun w hw => by
    by_contra h
    have h' : G x < G w := lt_of_le_of_ne (not_lt.1 h) (G.injective.ne hw.symm)
    refine absurd hd (not_le.2 (card_lt_card (ssubset_iff_of_subset sub |>.2 ⟨(x, w), ?_, ?_⟩)))
    · exact Finset.mem_filter.2 ⟨mem_univ _, h', ht w hw⟩
    · intro hm; exact lt_asymm (Finset.mem_filter.1 hm).2.1 (hs w hw)
  refine ext_lt fun y z h => ?_
  by_cases hz : z = x
  · subst hz; exact hs y fun e => by rw [e] at h; exact lt_irrefl _ h
  · by_cases hy : y = x
    · subst hy; exact absurd h (lt_asymm (hG z hz))
    · exact (ho y z hy hz).1 h

/-! ### Step 1: facets -/

/-- The ranking without x. -/
noncomputable def del (x : Fin (n + 1)) (r : Rk (n + 1)) : Rk n :=
  rankOf (fun y => r (x.succAbove y)) fun _ _ h => Fin.succAbove_right_injective (r.injective h)

/-- The place of z when x is put at c, with c = 0 for the top and c = n + 1 for the bottom. -/
def insKey (x : Fin (n + 1)) (c : ℕ) (s : Rk n) (z : Fin (n + 1)) : ℕ :=
  match finSuccEquiv' x z with
  | none => c
  | some y => (s y : ℕ) + 1

lemma insKey_at (x : Fin (n + 1)) (c : ℕ) (s : Rk n) : insKey x c s x = c := by
  unfold insKey; rw [finSuccEquiv'_at]

lemma insKey_above (x : Fin (n + 1)) (c : ℕ) (s : Rk n) (y : Fin n) :
    insKey x c s (x.succAbove y) = s y + 1 := by
  unfold insKey; rw [finSuccEquiv'_succAbove]

lemma insKey_inj (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) (s : Rk n) :
    Function.Injective (insKey x c s) := fun y z h => by
  rcases Fin.eq_self_or_eq_succAbove x y with hy | ⟨y, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove x z with hz | ⟨z, rfl⟩
  · exact hy.trans hz.symm
  · rw [hy, insKey_at, insKey_above] at h
    have := (s z).2; omega
  · rw [hz, insKey_at, insKey_above] at h
    have := (s y).2; omega
  · rw [insKey_above, insKey_above] at h
    rw [s.injective (Fin.ext (by omega) : s y = s z)]

/-- The ranking with x put at the top or the bottom. -/
noncomputable def ins (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) (s : Rk n) : Rk (n + 1) :=
  rankOf (insKey x c s) (insKey_inj x hc s)

lemma del_lt (x : Fin (n + 1)) (r : Rk (n + 1)) (y z : Fin n) :
    del x r y < del x r z ↔ r (x.succAbove y) < r (x.succAbove z) := rankOf_lt_iff _ _ _ _

lemma ins_lt (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) (s : Rk n) (y z : Fin n) :
    ins x hc s (x.succAbove y) < ins x hc s (x.succAbove z) ↔ s y < s z := by
  unfold ins
  rw [rankOf_lt_iff, insKey_above, insKey_above, Fin.lt_def]; omega

lemma del_ins (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) (s : Rk n) : del x (ins x hc s) = s :=
  ext_lt fun y z h => by rwa [del_lt, ins_lt] at h

lemma del_dist (x : Fin (n + 1)) (r r' : Rk (n + 1)) : dist (del x r) (del x r') ≤ dist r r' := by
  unfold dist disagree
  refine card_le_card_of_injOn (fun p => (x.succAbove p.1, x.succAbove p.2)) (fun p hp => ?_) ?_
  · have hp := Finset.mem_coe.1 hp
    rw [Finset.mem_filter, del_lt, del_lt] at hp
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, hp.2⟩)
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2)

lemma ins_dist (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) (s s' : Rk n) :
    dist (ins x hc s) (ins x hc s') ≤ dist s s' := by
  unfold dist disagree
  refine (card_le_card (t := (univ.filter fun p : Fin n × Fin n => s p.1 < s p.2 ∧ s' p.2 < s' p.1).image
    fun p => (x.succAbove p.1, x.succAbove p.2)) fun p hp => ?_).trans card_image_le
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
  obtain ⟨y, z⟩ := p
  dsimp only at h1 h2
  rcases Fin.eq_self_or_eq_succAbove x y with hy | ⟨y, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove x z with hz | ⟨z, rfl⟩
  · rw [hy, hz] at h1; exact absurd h1 (lt_irrefl _)
  · subst hy
    unfold ins at h1 h2
    rw [rankOf_lt_iff, insKey_at, insKey_above] at h1 h2
    omega
  · subst hz
    unfold ins at h1 h2
    rw [rankOf_lt_iff, insKey_at, insKey_above] at h1 h2
    omega
  · rw [ins_lt] at h1 h2
    exact mem_image.2 ⟨(y, z), Finset.mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩

/-- x is at the place that c stands for. -/
def At (r : Rk (n + 1)) (x : Fin (n + 1)) (c : ℕ) : Prop := (c = 0 ∧ IsTop r x) ∨ (c = n + 1 ∧ IsBot r x)

lemma ins_del {r : Rk (n + 1)} {x : Fin (n + 1)} {c : ℕ} (hc : c = 0 ∨ c = n + 1) (h : At r x c) :
    ins x hc (del x r) = r := by
  refine (ext_lt fun y z hyz => ?_).symm
  unfold ins
  rw [rankOf_lt_iff]
  rcases Fin.eq_self_or_eq_succAbove x y with hy | ⟨y, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove x z with hz | ⟨z, rfl⟩
  · rw [hy, hz] at hyz; exact absurd hyz (lt_irrefl _)
  · subst hy
    rw [insKey_at, insKey_above]
    rcases h with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact absurd hyz (lt_asymm (hb _ (Fin.succAbove_ne _ _)))
  · subst hz
    rw [insKey_at, insKey_above]
    rcases h with ⟨-, ht⟩ | ⟨h0, -⟩
    · exact absurd hyz (lt_asymm (ht _ (Fin.succAbove_ne _ _)))
    · have := (del z r y).2; omega
  · rw [insKey_above, insKey_above]
    have := Fin.lt_def.1 ((del_lt x r y z).2 hyz)
    omega

/-- Voter 1 decides the order of the others when x is at the place c on both rankings. -/
def Decides (F : Rk (n + 1) → Rk (n + 1) → Rk (n + 1)) (x : Fin (n + 1)) (c : ℕ) : Prop :=
  ∀ s t, At s x c → At t x c → ∀ y z, y ≠ x → z ≠ x → (F s t y < F s t z ↔ s y < s z)

/-- The statement of the proposition: one of the two voters is a dictator. -/
def Dict (n : ℕ) : Prop :=
  ∀ F : Rk n → Rk n → Rk n, Local2 F → (∀ r, F r r = r) → (∀ s t, F s t = s) ∨ ∀ s t, F s t = t

/-- **Step 1**: on every facet one voter decides. -/
lemma facet (hD : Dict n) {F : Rk (n + 1) → Rk (n + 1) → Rk (n + 1)} (hF : Local2 F) (hu : ∀ r, F r r = r)
    (x : Fin (n + 1)) {c : ℕ} (hc : c = 0 ∨ c = n + 1) : Decides F x c ∨ Decides (fun s t => F t s) x c := by
  have h := hD (fun s t => del x (F (ins x hc s) (ins x hc t)))
    ⟨fun s s' t h => (del_dist _ _ _).trans (hF.1 _ _ _ ((ins_dist x hc s s').trans h)),
      fun s t t' h => (del_dist _ _ _).trans (hF.2 _ _ _ ((ins_dist x hc t t').trans h))⟩
    fun r => by rw [hu, del_ins]
  have key : ∀ (G : Rk (n + 1)) (s : Rk (n + 1)), del x G = del x s →
      ∀ y z, y ≠ x → z ≠ x → (G y < G z ↔ s y < s z) := fun G s e y z hy hz => by
    obtain ⟨y, rfl⟩ := (Fin.eq_self_or_eq_succAbove x y).resolve_left hy
    obtain ⟨z, rfl⟩ := (Fin.eq_self_or_eq_succAbove x z).resolve_left hz
    rw [← del_lt, ← del_lt, e]
  rcases h with h | h
  · refine Or.inl fun s t hs ht => key _ _ ?_
    have := h (del x s) (del x t)
    rwa [ins_del hc hs, ins_del hc ht] at this
  · refine Or.inr fun s t hs ht => key _ _ ?_
    have := h (del x t) (del x s)
    rwa [ins_del hc hs, ins_del hc ht] at this

/-- **Step 2**: the facets "x first" and "y last" do not have different dictators. -/
lemma clash (h4 : 4 ≤ n + 1) {F : Rk (n + 1) → Rk (n + 1) → Rk (n + 1)} {x y : Fin (n + 1)} (hxy : x ≠ y)
    (h1 : Decides F x 0) (h2 : Decides (fun s t => F t s) y (n + 1)) : False := by
  have h2c : 2 ≤ #(univ \ ({x, y} : Finset (Fin (n + 1)))) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h2c
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at ha hb
  let k : Fin (n + 1) → ℕ := fun z => if z = x then 0 else if z = y then n + 2 else (z : ℕ) + 1
  have hk : Function.Injective k := fun u v h => by
    have hu := u.2
    have hv := v.2
    simp only [k] at h
    split_ifs at h with c1 c2 c3 c4 c5 c6 c7 <;> omega
  let s := rankOf k hk
  have hk' : Function.Injective fun z => k (Equiv.swap a b z) := fun u v h =>
    (Equiv.swap a b).injective (hk h)
  let t := rankOf (fun z => k (Equiv.swap a b z)) hk'
  have kx : k x = 0 := by simp [k]
  have ky : k y = n + 2 := by simp [k, hxy.symm]
  have kb : ∀ z, z ≠ y → k z < n + 2 := fun z hz => by
    have := z.2
    simp only [k, hz, ite_false]; split_ifs <;> omega
  have kp : ∀ z, z ≠ x → 0 < k z := fun z hz => by
    simp only [k, hz, ite_false]; split_ifs <;> omega
  have sx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1)
  have sy : Equiv.swap a b y = y := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.2) (Ne.symm hb.2)
  have s1 : IsTop s x := fun z hz => by
    simp only [s]; rw [rankOf_lt_iff, kx]; exact kp z hz
  have s2 : IsBot s y := fun z hz => by
    simp only [s]; rw [rankOf_lt_iff, ky]; exact kb z hz
  have t1 : IsTop t x := fun z hz => by
    simp only [t]; rw [rankOf_lt_iff, sx, kx]
    exact kp _ fun e => hz ((Equiv.swap a b).injective (e.trans sx.symm))
  have t2 : IsBot t y := fun z hz => by
    simp only [t]; rw [rankOf_lt_iff, sy, ky]
    exact kb _ fun e => hz ((Equiv.swap a b).injective (e.trans sy.symm))
  have e1 := h1 s t (Or.inl ⟨rfl, s1⟩) (Or.inl ⟨rfl, t1⟩) a b ha.1 hb.1
  have e2 := h2 t s (Or.inr ⟨rfl, t2⟩) (Or.inr ⟨rfl, s2⟩) a b ha.2 hb.2
  dsimp only at e2
  rw [e1] at e2
  simp only [s, t] at e2
  rw [rankOf_lt_iff, rankOf_lt_iff, Equiv.swap_apply_left, Equiv.swap_apply_right] at e2
  rcases lt_or_gt_of_ne (hk.ne hab) with h | h
  · exact lt_asymm h (e2.1 h)
  · exact lt_asymm h (e2.2 h)

/-- If voter 1 decides on one facet "x first", voter 1 is the dictator. -/
lemma one_facet (h4 : 4 ≤ n) (hD : Dict n) {F : Rk (n + 1) → Rk (n + 1) → Rk (n + 1)} (hF : Local2 F)
    (hu : ∀ r, F r r = r) {x₀ : Fin (n + 1)} (h0 : Decides F x₀ 0) (s t : Rk (n + 1)) : F s t = s := by
  have top := fun x => facet hD hF hu x (Or.inl rfl : 0 = 0 ∨ 0 = n + 1)
  have bot := fun x => facet hD hF hu x (Or.inr rfl : n + 1 = 0 ∨ n + 1 = n + 1)
  -- from a first place to every other last place and back
  have b1 : ∀ x y, x ≠ y → Decides F x 0 → Decides F y (n + 1) := fun x y hxy h =>
    (bot y).resolve_right fun h' => clash (by omega) hxy h h'
  have t1 : ∀ x y, x ≠ y → Decides F y (n + 1) → Decides F x 0 := fun x y hxy h =>
    (top x).resolve_right fun h' => clash (F := fun s t => F t s) (by omega) hxy h' h
  have other : ∀ x y : Fin (n + 1), ∃ z, z ≠ x ∧ z ≠ y := fun x y => by
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card (s := ({x, y} : Finset (Fin (n + 1)))) (t := univ)
      (by rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_le_two (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hz
    exact ⟨z, hz⟩
  have T : ∀ x, Decides F x 0 := fun x => by
    obtain ⟨y, hy, hy'⟩ := other x x₀
    exact t1 x y hy.symm (b1 x₀ y hy'.symm h0)
  have B : ∀ y, Decides F y (n + 1) := fun y => by
    obtain ⟨x, hx, -⟩ := other y y
    exact b1 x y hx (T x)
  have walk : ∀ s t, dist (F s t) t ≤ dist s t := fun s t => by
    have := lip (f := fun s => F s t) (fun r r' h => hF.1 r r' t h) s t
    rwa [hu] at this
  exact core (by omega) hF hu
    (fun s t a hs ht => same_top hs ht (T a s t (Or.inl ⟨rfl, hs⟩) (Or.inl ⟨rfl, ht⟩)) (walk s t))
    (fun s t b hs ht => same_bot hs ht (B b s t (Or.inr ⟨rfl, hs⟩) (Or.inr ⟨rfl, ht⟩)) (walk s t)) s t

/-- **Proposition 14**: from four alternatives on, every local unanimous rule of two voters is a dictatorship, if
this holds for four. -/
theorem prop14 (h : Dict 4) (n : ℕ) (hn : 4 ≤ n) : Dict n := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    intro F hF hu
    rcases facet ih hF hu 0 (Or.inl rfl : 0 = 0 ∨ 0 = n + 1) with h0 | h0
    · exact Or.inl (one_facet hn ih hF hu h0)
    · exact Or.inr fun s t =>
        one_facet (F := fun s t => F t s) hn ih ⟨fun s s' t => hF.2 t s s', fun s t t' => hF.1 t t' s⟩ hu h0 t s

end Permutohedron
