/-
  A covering lemma for the simplex, and from it symmetric equilibria and Brouwer's theorem for the simplex.

  Mathlib has no fixed point theorem for continuous maps. The proof here is Sperner's argument, with chains modulo 2
  in place of a triangulation. A chain is a sum modulo 2 of lists of points. `bd` is the boundary and `sd` the
  barycentric subdivision: the subdivision of a list is the cone from its midpoint over the subdivision of its
  boundary. It commutes with the boundary by its definition (`bd_sd`), so nothing about how the pieces fit together
  is needed.

  * `door`, `doors`: among the lists that arise from a list of m + 1 labels up to m by leaving one out, the number of
    those with all labels below m is odd exactly when the list has all labels up to m.
  * `sperner`: if the label of a point is always a coordinate that is not 0 there, then in every subdivision of the
    simplex the lists with all labels are odd in number, so there is one.
  * `fine`: in the k-th subdivision the points of a list are within (1 − 1/n)^k of each other.
  * `cover`: if closed sets A_a, one for each alternative, are such that every lottery x lies in some A_a with x_a > 0,
    then some lottery lies in all of them.
  * `equilibrium`: for W continuous on the lotteries there is a lottery p with W_a(p) ≤ Σ_b p_b W_b(p) for every a.
  * `brouwer`: a continuous map of the simplex into itself has a fixed point.
-/
module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace SimplexCover

/-! ### Chains modulo 2 -/

section Chains

variable {E : Type*}

/-- Sums modulo 2 of lists of points. -/
abbrev Ch (E : Type*) := List E →₀ ZMod 2

/-- The linear map with given values on lists. -/
noncomputable abbrev lin {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] (f : List E → X) : Ch E →ₗ[ZMod 2] X :=
  Finsupp.linearCombination (ZMod 2) f

/-- A list as a chain. -/
noncomputable abbrev one (l : List E) : Ch E := Finsupp.single l 1

lemma lin_one {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] (f : List E → X) (l : List E) :
    lin f (one l) = f l := by simp [lin, one]

lemma lin_ext {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] {f g : Ch E →ₗ[ZMod 2] X}
    (h : ∀ l, f (one l) = g (one l)) (c : Ch E) : f c = g c := by
  have : f = g := Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l)
  rw [this]

/-- The cone from v: v is put in front of every list. -/
noncomputable def cone (v : E) : Ch E →ₗ[ZMod 2] Ch E := lin fun l => one (v :: l)

/-- The boundary of a list: the sum of the lists with one point left out. -/
noncomputable def bdL : List E → Ch E
  | [] => 0
  | v :: l => one l + cone v (bdL l)

noncomputable def bd : Ch E →ₗ[ZMod 2] Ch E := lin bdL

lemma bd_one (l : List E) : bd (one l) = bdL l := lin_one _ _

lemma cone_one (v : E) (l : List E) : cone v (one l) = one (v :: l) := lin_one _ _

lemma bd_cone (v : E) (c : Ch E) : bd (cone v c) = c + cone v (bd c) :=
  lin_ext (f := bd ∘ₗ cone v) (g := LinearMap.id + cone v ∘ₗ bd) (fun l => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, cone_one, bd_one]
    rfl) c

lemma bd_bdL (l : List E) : bd (bdL l) = 0 := by
  induction l with
  | nil => simp [bdL]
  | cons v l ih =>
    show bd (one l + cone v (bdL l)) = 0
    rw [map_add, bd_one, bd_cone, ih, map_zero, add_zero, ZModModule.add_self]

lemma bd_bd (c : Ch E) : bd (bd c) = 0 :=
  lin_ext (f := bd ∘ₗ bd) (g := 0) (fun l => by simp only [LinearMap.comp_apply, bd_one, bd_bdL]; rfl) c

variable [AddCommGroup E] [Module ℝ E]

/-- The midpoint of a list. -/
noncomputable def mid (l : List E) : E := (l.length : ℝ)⁻¹ • l.sum

/-- The barycentric subdivision of lists of n points. -/
noncomputable def sd : ℕ → Ch E →ₗ[ZMod 2] Ch E
  | 0 => LinearMap.id
  | n + 1 => lin fun l => cone (mid l) (sd n (bdL l))

lemma sd_one (n : ℕ) (l : List E) : sd (n + 1) (one l) = cone (mid l) (sd n (bdL l)) := lin_one _ _

/-- Subdivision commutes with the boundary. -/
lemma bd_sd (n : ℕ) : ∀ c : Ch E, bd (sd (n + 1) c) = sd n (bd c) := by
  induction n with
  | zero =>
    refine lin_ext (f := bd ∘ₗ sd 1) (g := sd 0 ∘ₗ bd) fun l => ?_
    simp only [LinearMap.comp_apply, sd_one, bd_cone, bd_one]
    show bdL l + cone (mid l) (bd (bdL l)) = bdL l
    rw [bd_bdL, map_zero, add_zero]
  | succ n ih =>
    refine lin_ext (f := bd ∘ₗ sd (n + 2)) (g := sd (n + 1) ∘ₗ bd) fun l => ?_
    simp only [LinearMap.comp_apply, sd_one, bd_cone, bd_one, ih, bd_bdL, map_zero, add_zero]

lemma bd_iter (n k : ℕ) (c : Ch E) : bd ((sd (n + 1))^[k] c) = (sd n)^[k] (bd c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, bd_sd]

lemma iter_add (n k : ℕ) (c d : Ch E) : (sd n)^[k] (c + d) = (sd n)^[k] c + (sd n)^[k] d := by
  induction k generalizing c d with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_add, ih]

end Chains

/-! ### Lists that occur in a chain -/

section Support

variable {E : Type*}

/-- The chains all of whose lists have the property P. -/
noncomputable abbrev Has (P : List E → Prop) : Submodule (ZMod 2) (Ch E) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {l | P l}

lemma has_one {P : List E → Prop} {l : List E} (h : P l) : one l ∈ Has P :=
  Finsupp.single_mem_supported _ _ h

lemma has_lin {E' : Type*} {P : List E → Prop} {Q : List E' → Prop} {f : List E → Ch E'} {c : Ch E}
    (hc : c ∈ Has P) (hf : ∀ l, P l → f l ∈ Has Q) : lin f c ∈ Has Q := by
  rw [lin, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (hf l (hc hl))

lemma has_mono {P Q : List E → Prop} (h : ∀ l, P l → Q l) {c : Ch E} (hc : c ∈ Has P) : c ∈ Has Q :=
  fun _ hl => h _ (hc hl)

lemma has_cone {P Q : List E → Prop} {v : E} {c : Ch E} (hc : c ∈ Has P) (h : ∀ l, P l → Q (v :: l)) :
    cone v c ∈ Has Q := has_lin hc fun l hl => has_one (h l hl)

/-- The lists of the boundary of l are l with one point left out. -/
lemma has_bd (l : List E) : bdL l ∈ Has fun t => t.Sublist l ∧ t.length + 1 = l.length := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons v l ih =>
    refine Submodule.add_mem _ (has_one ⟨List.sublist_cons_self v l, rfl⟩) (has_cone ih fun t ht => ⟨ht.1.cons_cons v, ?_⟩)
    simpa using ht.2

end Support

/-! ### Counting doors -/

section Doors

variable {E : Type*} (L : E → ℕ)

/-- Whether the labels of a list are u, in some order. -/
def ind (u : List ℕ) (l : List E) : ZMod 2 := if (l.map L).Perm u then 1 else 0

lemma lin_cone (φ : List E → ZMod 2) (v : E) (c : Ch E) : lin φ (cone v c) = lin (fun l => φ (v :: l)) c :=
  lin_ext (f := lin φ ∘ₗ cone v) (g := lin fun l => φ (v :: l))
    (fun l => by rw [LinearMap.comp_apply, cone_one, lin_one, lin_one]) c

lemma ind_cons (u : List ℕ) (v : E) (l : List E) :
    ind L u (v :: l) = if L v ∈ u then ind L (u.erase (L v)) l else 0 := by
  unfold ind
  by_cases h : L v ∈ u
  · simp [h, List.cons_perm_iff_perm_erase]
  · simp [h, List.cons_perm_iff_perm_erase]

lemma step (u : List ℕ) (v : E) (l : List E) : lin (ind L u) (bdL (v :: l)) =
    ind L u l + if L v ∈ u then lin (ind L (u.erase (L v))) (bdL l) else 0 := by
  show lin (ind L u) (one l + cone v (bdL l)) = _
  rw [map_add, lin_one, lin_cone]
  congr 1
  by_cases h : L v ∈ u
  · simp only [ind_cons, h, ite_true]
  · simp only [ind_cons, h, ite_false]
    have : lin (fun _ : List E => (0 : ZMod 2)) = 0 := by ext; simp
    rw [this]; rfl

/-- The number of points that can be left out of l so that the labels u remain: as many as bear the label that is too
many. -/
lemma door (l : List E) : ∀ u : List ℕ,
    (∀ a, (l.map L).Perm (a :: u) → lin (ind L u) (bdL l) = ((l.map L).count a : ZMod 2)) ∧
      ((∀ a, ¬ (l.map L).Perm (a :: u)) → lin (ind L u) (bdL l) = 0) := by
  induction l with
  | nil =>
    refine fun u => ⟨fun a h => absurd h.symm (by simp), fun _ => map_zero _⟩
  | cons v l ih =>
    refine fun u => ⟨fun a h => ?_, fun h => ?_⟩
    · rw [step]
      rw [List.map_cons] at h ⊢
      by_cases hv : L v = a
      · subst hv
        have h1 : (l.map L).Perm u := h.cons_inv
        rw [List.count_cons_self, ind, ite_eq_left h1]
        by_cases hu : L v ∈ u
        · rw [ite_eq_left hu, (ih _).1 (L v) (h1.trans (List.perm_cons_erase hu))]
          push_cast; ring
        · rw [ite_eq_right hu, h1.count_eq, List.count_eq_zero_of_not_mem hu]
          simp
      · have hu : L v ∈ u := by
          have := h.subset (List.mem_cons_self)
          exact (List.mem_cons.1 this).resolve_left hv
        have h1 : (l.map L).Perm (a :: u.erase (L v)) := by
          have h2 : (L v :: l.map L).Perm (L v :: a :: u.erase (L v)) :=
            h.trans (((List.perm_cons_erase hu).cons a).trans (List.Perm.swap _ _ _))
          exact h2.cons_inv
        have h3 : ¬ (l.map L).Perm u := fun h4 => hv (by
          have h5 : (L v :: u).Perm (a :: u) := (h4.symm.cons _).trans h
          have h6 := h5.count_eq a
          by_contra hne
          rw [List.count_cons_self, List.count_cons_of_ne hne] at h6
          omega)
        rw [ind, ite_eq_right h3, ite_eq_left hu, (ih _).1 a h1, zero_add, List.count_cons_of_ne hv]
    · rw [step]
      rw [List.map_cons] at h
      have h1 : ¬ (l.map L).Perm u := fun h2 => h (L v) (h2.cons _)
      rw [ind, ite_eq_right h1, zero_add]
      by_cases hu : L v ∈ u
      · rw [ite_eq_left hu]
        refine (ih _).2 fun a h2 => h a ?_
        exact (h2.cons _).trans ((List.Perm.swap _ _ _).trans ((List.perm_cons_erase hu).symm.cons a))
      · rw [ite_eq_right hu]

/-- Modulo 2, a list with labels up to m has all of them exactly as often as its boundary has all labels below m. -/
lemma doors (m : ℕ) {l : List E} (hl : ∀ v ∈ l, L v < m + 1) :
    ind L (List.range (m + 1)) l = lin (ind L (List.range m)) (bdL l) := by
  have hr : (List.range (m + 1)).Perm (m :: List.range m) := by
    rw [List.range_succ]; exact List.perm_append_singleton _ _
  by_cases h : ∃ a, (l.map L).Perm (a :: List.range m)
  · obtain ⟨a, ha⟩ := h
    rw [(door L l _).1 a ha, ha.count_eq, List.count_cons_self]
    have hm : a ∈ l.map L := ha.symm.subset List.mem_cons_self
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
    rcases (Nat.lt_succ_iff.1 (hl v hv)).eq_or_lt with h1 | h1
    · rw [h1] at ha ⊢
      rw [ind, ite_eq_left (ha.trans hr.symm), List.count_eq_zero_of_not_mem (by simp)]
      simp
    · have h2 : ¬ (l.map L).Perm (List.range (m + 1)) := fun h3 => by
        have h4 := (ha.symm.trans h3).count_eq (L v)
        rw [List.count_cons_self, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 h1),
          List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 (hl v hv))] at h4
        omega
      rw [ind, ite_eq_right h2, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 h1)]
      decide
  · push Not at h
    rw [(door L l _).2 h, ind, ite_eq_right fun h1 => h m (h1.trans hr)]

end Doors

/-! ### Subdivision stays in convex sets and becomes fine -/

section Fine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mid_mem {K : Set E} (hK : Convex ℝ K) : ∀ {l : List E}, l ≠ [] → (∀ v ∈ l, v ∈ K) → mid l ∈ K := by
  intro l hl h
  have hn : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have e : mid l = ∑ i : Fin l.length, (l.length : ℝ)⁻¹ • l.get i := by
    unfold mid
    rw [← smul_sum, ← List.sum_ofFn, List.ofFn_get]
  rw [e]
  refine hK.sum_mem (fun _ _ => by positivity) ?_ fun i _ => h _ (List.get_mem _ _)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']

/-- The midpoint of n points at distances up to D is within (1 − 1/n) D of each. -/
lemma mid_near {l : List E} {D : ℝ} (hD : ∀ v ∈ l, ∀ w ∈ l, dist v w ≤ D) {v : E} (hv : v ∈ l) :
    dist (mid l) v ≤ (1 - (l.length : ℝ)⁻¹) * D := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hv
  have hn : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_of_mem hv
  have e : mid l - l.get i = (l.length : ℝ)⁻¹ • ∑ j : Fin l.length, (l.get j - l.get i) := by
    unfold mid
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub, ← List.sum_ofFn, List.ofFn_get,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∑ j : Fin l.length, (l.get j - l.get i)‖ ≤ (l.length - 1) * D := by
    refine (norm_sum_le _ _).trans ?_
    rw [← add_sum_erase _ _ (mem_univ i), sub_self, norm_zero, zero_add]
    refine (sum_le_card_nsmul _ _ D fun j _ => ?_).trans_eq ?_
    · rw [← dist_eq_norm]; exact hD _ (List.get_mem _ _) _ (List.get_mem _ _)
    · rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (List.length_pos_of_mem hv), Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

/-- The lists of the subdivision of a list of n points: n points in every convex set that contains the old ones, and
nearer to each other. -/
lemma has_sd {N : ℕ} : ∀ (n : ℕ) (l : List E), l.length = n → n ≤ N → ∀ D : ℝ, 0 ≤ D →
    (∀ v ∈ l, ∀ w ∈ l, dist v w ≤ D) → sd n (one l) ∈ Has fun t => t.length = n ∧
      (∀ K : Set E, Convex ℝ K → (∀ v ∈ l, v ∈ K) → ∀ v ∈ t, v ∈ K) ∧
      ∀ v ∈ t, ∀ w ∈ t, dist v w ≤ (1 - (N : ℝ)⁻¹) * D := by
  intro n
  induction n with
  | zero =>
    intro l hl _ D _ _
    have : l = [] := List.length_eq_zero_iff.1 hl
    subst this
    exact has_one ⟨rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl hN D hD hd
    have hne : l ≠ [] := fun h => by simp [h] at hl
    have hN0 : (0 : ℝ) < n + 1 := by positivity
    have hr : 1 - (l.length : ℝ)⁻¹ ≤ 1 - (N : ℝ)⁻¹ := by
      rw [hl]
      have : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
      have := inv_anti₀ (by exact_mod_cast hN0) this
      linarith
    have hr0 : 0 ≤ 1 - (N : ℝ)⁻¹ := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)).trans hN
      linarith [inv_le_one_of_one_le₀ this]
    rw [sd_one]
    have h1 : sd n (bdL l) ∈ Has fun t => t.length = n ∧
        (∀ K : Set E, Convex ℝ K → (∀ v ∈ l, v ∈ K) → ∀ v ∈ t, v ∈ K) ∧
        ∀ v ∈ t, ∀ w ∈ t, dist v w ≤ (1 - (N : ℝ)⁻¹) * D := by
      have e : sd n (bdL l) = lin (fun t => sd n (one t)) (bdL l) :=
        lin_ext (f := sd n) (g := lin fun t => sd n (one t)) (fun t => (lin_one (fun t => sd n (one t)) t).symm) _
      rw [e]
      refine has_lin (has_bd l) fun t ht => ?_
      refine has_mono ?_ (ih t (by omega) (by omega) D hD fun v hv w hw => hd v (ht.1.subset hv) w (ht.1.subset hw))
      exact fun s hs => ⟨hs.1, fun K hK h => hs.2.1 K hK fun v hv => h v (ht.1.subset hv), hs.2.2⟩
    refine has_cone h1 fun t ht => ⟨by simp [ht.1], fun K hK h v hv => ?_, fun v hv w hw => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact mid_mem hK hne h
      · exact ht.2.1 K hK h v hv
    · have near : ∀ x ∈ t, dist (mid l) x ≤ (1 - (N : ℝ)⁻¹) * D := fun x hx => by
        have h2 := ht.2.1 (Metric.closedBall (mid l) ((1 - (N : ℝ)⁻¹) * D)) (convex_closedBall _ _)
          (fun v hv => by
            rw [Metric.mem_closedBall, dist_comm]
            exact (mid_near hd hv).trans (mul_le_mul_of_nonneg_right hr hD)) x hx
        rwa [Metric.mem_closedBall, dist_comm] at h2
      rcases List.mem_cons.1 hv with rfl | hv <;> rcases List.mem_cons.1 hw with rfl | hw
      · rw [dist_self]; exact mul_nonneg hr0 hD
      · exact near w hw
      · rw [dist_comm]; exact near v hv
      · exact ht.2.2 v hv w hw

/-- The same after k subdivisions. -/
lemma fine {n : ℕ} (k : ℕ) {l : List E} (hl : l.length = n) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ v ∈ l, ∀ w ∈ l, dist v w ≤ D) : (sd n)^[k] (one l) ∈ Has fun t => t.length = n ∧
      (∀ K : Set E, Convex ℝ K → (∀ v ∈ l, v ∈ K) → ∀ v ∈ t, v ∈ K) ∧
      ∀ v ∈ t, ∀ w ∈ t, dist v w ≤ (1 - (n : ℝ)⁻¹) ^ k * D := by
  have hr0 : 0 ≤ 1 - (n : ℝ)⁻¹ := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n by exact_mod_cast h)]
  induction k with
  | zero => exact has_one ⟨hl, fun _ _ h => h, by simpa using hd⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : ∀ c : Ch E, sd n c = lin (fun t => sd n (one t)) c :=
      lin_ext (f := sd n) (g := lin fun t => sd n (one t)) fun t => (lin_one (fun t => sd n (one t)) t).symm
    rw [e]
    refine has_lin ih fun t ht => has_mono ?_ (has_sd n t ht.1 le_rfl _ (mul_nonneg (pow_nonneg hr0 k) hD) ht.2.2)
    exact fun s hs => ⟨hs.1, fun K hK h => hs.2.1 K hK (ht.2.1 K hK h), by
      simpa only [pow_succ', mul_assoc] using hs.2.2⟩

end Fine

/-! ### Sperner's lemma -/

section Sperner

variable {n : ℕ}

/-- A lottery. -/
def Lot {C : Type*} [Fintype C] (x : C → ℝ) : Prop := (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1

lemma lot_convex {C : Type*} [Fintype C] : Convex ℝ {x : C → ℝ | Lot x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun c => add_nonneg (mul_nonneg ha (hx.1 c)) (mul_nonneg hb (hy.1 c)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2, mul_one, hab]

/-- The sure lotteries, numbered; beyond n the value does not matter. -/
def vert (n i : ℕ) : Fin n → ℝ := fun j => if (j : ℕ) = i then 1 else 0

lemma vert_lot {i : ℕ} (h : i < n) : Lot (vert n i) := by
  refine ⟨fun j => by unfold vert; split_ifs <;> norm_num, ?_⟩
  unfold vert
  rw [sum_eq_single (⟨i, h⟩ : Fin n) (fun j _ hj => ite_eq_right fun e => hj (Fin.ext e)) (by simp)]
  simp

/-- The first m sure lotteries. -/
def corner (n : ℕ) : ℕ → List (Fin n → ℝ)
  | 0 => []
  | m + 1 => vert n m :: corner n m

lemma corner_length (m : ℕ) : (corner n m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [corner, ih]

lemma corner_mem {m : ℕ} {v : Fin n → ℝ} (h : v ∈ corner n m) : ∃ i < m, v = vert n i := by
  induction m with
  | zero => simp [corner] at h
  | succ m ih =>
    rcases List.mem_cons.1 h with h | h
    · exact ⟨m, by omega, h⟩
    · obtain ⟨i, hi, e⟩ := ih h; exact ⟨i, by omega, e⟩

/-- A list of the boundary leaves out one of them. -/
lemma corner_bd (m : ℕ) : bdL (corner n m) ∈ Has fun t => ∃ i < m, ∀ v ∈ t, ∃ j < m, j ≠ i ∧ v = vert n j := by
  induction m with
  | zero => exact Submodule.zero_mem _
  | succ m ih =>
    refine Submodule.add_mem _ (has_one ⟨m, by omega, fun v hv => ?_⟩) (has_cone ih fun t ht => ?_)
    · obtain ⟨j, hj, e⟩ := corner_mem hv; exact ⟨j, by omega, by omega, e⟩
    · obtain ⟨i, hi, h⟩ := ht
      refine ⟨i, by omega, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨m, by omega, by omega, rfl⟩
      · obtain ⟨j, hj, hji, e⟩ := h v hv; exact ⟨j, by omega, hji, e⟩

/-- The lotteries without the alternative i. -/
def without (n i : ℕ) : Set (Fin n → ℝ) := {x | Lot x ∧ ∀ j : Fin n, (j : ℕ) = i → x j = 0}

lemma without_convex (i : ℕ) : Convex ℝ (without n i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨lot_convex hx.1 hy.1 ha hb hab, fun j hj => ?_⟩
  simp [hx.2 j hj, hy.2 j hj]

lemma vert_without {i j : ℕ} (hj : j < n) (h : j ≠ i) : vert n j ∈ without n i :=
  ⟨vert_lot hj, fun _ hk => ite_eq_right fun e => h (e.symm.trans hk)⟩

lemma vert_dist (i j : ℕ) : dist (vert n i) (vert n j) ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun k => ?_
  unfold vert
  rw [Real.dist_eq]
  split_ifs <;> norm_num

/-- What subdivision keeps of a list: every convex set that contains it. -/
lemma has_iter (m k : ℕ) {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) {t : List (Fin n → ℝ)} (ht : t.length = m)
    (h : ∀ v ∈ t, v ∈ K) (hv : ∀ v ∈ t, ∃ j, v = vert n j) : (sd m)^[k] (one t) ∈ Has fun s => ∀ v ∈ s, v ∈ K :=
  has_mono (fun _ hs => hs.2.1 K hK h) (fine k ht zero_le_one fun v h1 w h2 => by
    obtain ⟨i, rfl⟩ := hv v h1
    obtain ⟨j, rfl⟩ := hv w h2
    exact vert_dist i j)

lemma lin_zero {P : List (Fin n → ℝ) → Prop} {φ : List (Fin n → ℝ) → ZMod 2} (h : ∀ l, P l → φ l = 0)
    {c : Ch (Fin n → ℝ)} (hc : c ∈ Has P) : lin φ c = 0 := by
  rw [lin, Finsupp.linearCombination_apply]
  exact sum_eq_zero fun l hl => by simp only [h l (hc hl), smul_zero]

lemma lin_congr {P : List (Fin n → ℝ) → Prop} {φ φ' : List (Fin n → ℝ) → ZMod 2} (h : ∀ l, P l → φ l = φ' l)
    {c : Ch (Fin n → ℝ)} (hc : c ∈ Has P) : lin φ c = lin φ' c := by
  rw [lin, lin, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact sum_congr rfl fun l hl => by simp only [h l (hc hl)]

/-- **Sperner's lemma**: in every subdivision the lists that bear all labels are odd in number. -/
theorem sperner {L : (Fin n → ℝ) → ℕ} (hL : ∀ x, Lot x → ∃ j : Fin n, L x = j ∧ x j ≠ 0) (k : ℕ) :
    ∀ m ≤ n, lin (ind L (List.range m)) ((sd m)^[k] (one (corner n m))) = 1 := by
  have avoid : ∀ i, ∀ x ∈ without n i, L x ≠ i := fun i x hx e => by
    obtain ⟨j, hj, h⟩ := hL x hx.1
    exact h (hx.2 j (hj.symm.trans e))
  intro m
  induction m with
  | zero =>
    intro _
    have e : (sd 0)^[k] (one (corner n 0)) = one [] := Function.iterate_fixed rfl k
    rw [e, lin_one]
    simp [ind]
  | succ m ih =>
    intro hm
    -- all labels in the subdivided corner are below m + 1
    have low : (sd (m + 1))^[k] (one (corner n (m + 1))) ∈ Has fun s => ∀ v ∈ s, L v < m + 1 := by
      have hK : Convex ℝ {x : Fin n → ℝ | Lot x ∧ ∀ j : Fin n, m + 1 ≤ (j : ℕ) → x j = 0} := by
        intro x hx y hy a b ha hb hab
        refine ⟨lot_convex hx.1 hy.1 ha hb hab, fun j hj => ?_⟩
        simp [hx.2 j hj, hy.2 j hj]
      refine has_mono (fun s hs v hv => ?_) (has_iter (m + 1) k hK (corner_length _) (fun v hv => ?_) fun v hv => ?_)
      · obtain ⟨j, hj, h⟩ := hL v (hs v hv).1
        by_contra hlt
        exact h ((hs v hv).2 j (by omega))
      · obtain ⟨i, hi, rfl⟩ := corner_mem hv
        exact ⟨vert_lot (by omega), fun j hj => ite_eq_right (by omega)⟩
      · obtain ⟨i, _, e⟩ := corner_mem hv; exact ⟨i, e⟩
    rw [lin_congr (fun l hl => doors L m hl) low]
    have e : ∀ c : Ch (Fin n → ℝ), lin (fun l => lin (ind L (List.range m)) (bdL l)) c =
        lin (ind L (List.range m)) (bd c) :=
      lin_ext (f := lin fun l => lin (ind L (List.range m)) (bdL l)) (g := lin (ind L (List.range m)) ∘ₗ bd)
        fun l => by rw [lin_one, LinearMap.comp_apply, bd_one]
    rw [e, bd_iter, bd_one]
    show lin (ind L (List.range m)) ((sd m)^[k] (one (corner n m) + cone (vert n m) (bdL (corner n m)))) = 1
    rw [iter_add, map_add, ih (by omega), add_eq_left]
    -- the other faces each miss a label below m
    have h1 : cone (vert n m) (bdL (corner n m)) ∈ Has fun t => t.length = m ∧
        ∃ i < m, ∀ v ∈ t, ∃ j < m + 1, j ≠ i ∧ v = vert n j := by
      have h2 := Submodule.mem_inf.2 ⟨corner_bd (n := n) m, has_bd (corner n m)⟩
      rw [← Finsupp.supported_inter] at h2
      refine has_cone h2 fun t ht => ⟨by have := ht.2.2; rw [corner_length] at this; simpa using this, ?_⟩
      obtain ⟨i, hi, h⟩ := ht.1
      refine ⟨i, hi, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨m, by omega, by omega, rfl⟩
      · obtain ⟨j, hj, hji, e⟩ := h v hv; exact ⟨j, by omega, hji, e⟩
    have e2 : ∀ c : Ch (Fin n → ℝ), (sd m)^[k] c = lin (fun t => (sd m)^[k] (one t)) c := fun c => by
      have : ∀ c, (sd m)^[k] c = ((sd m) ^ k : Ch (Fin n → ℝ) →ₗ[ZMod 2] _) c := fun c => by
        rw [pow_apply_eq_iterate]
      simp only [this]
      exact lin_ext (f := (sd m) ^ k) (g := lin fun t => ((sd m) ^ k : Ch (Fin n → ℝ) →ₗ[ZMod 2] _) (one t))
        (fun t => (lin_one (fun t => ((sd m) ^ k : Ch (Fin n → ℝ) →ₗ[ZMod 2] _) (one t)) t).symm) c
    rw [e2]
    refine lin_zero (P := fun s => ∃ i < m, ∀ v ∈ s, L v ≠ i) (fun s hs => ?_) (has_lin h1 fun t ht => ?_)
    · obtain ⟨i, hi, h⟩ := hs
      refine ite_eq_right fun hp => ?_
      obtain ⟨v, hv, e⟩ := List.mem_map.1 (hp.symm.subset (List.mem_range.2 hi))
      exact h v hv e
    · obtain ⟨hl, i, hi, h⟩ := ht
      refine has_mono (fun s hs => ⟨i, hi, fun v hv => avoid i v (hs v hv)⟩)
        (has_iter m k (without_convex i) hl (fun v hv => ?_) fun v hv => ?_)
      · obtain ⟨j, hj, hji, rfl⟩ := h v hv; exact vert_without (by omega) hji
      · obtain ⟨j, _, _, e⟩ := h v hv; exact ⟨j, e⟩

end Sperner

/-! ### The covering lemma -/

lemma lot_compact {C : Type*} [Fintype C] : IsCompact {x : C → ℝ | Lot x} := by
  refine (isCompact_Icc (a := (0 : C → ℝ)) (b := 1)).of_isClosed_subset ?_ fun x hx => ⟨hx.1, fun a => ?_⟩
  · simp only [Lot, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [Pi.one_apply, ← hx.2]; exact single_le_sum (fun b _ => hx.1 b) (mem_univ a)

lemma cover_fin {n : ℕ} (hn : 0 < n) {A : Fin n → Set (Fin n → ℝ)} (hA : ∀ i, IsClosed (A i))
    (h : ∀ x, Lot x → ∃ i, x ∈ A i ∧ x i ≠ 0) : ∃ x, Lot x ∧ ∀ i, x ∈ A i := by
  classical
  let L : (Fin n → ℝ) → ℕ := fun x => if hx : Lot x then ((h x hx).choose : ℕ) else 0
  have hL : ∀ x (hx : Lot x), L x = ((h x hx).choose : ℕ) := fun x hx => dite_eq_left hx
  -- in every subdivision a list that bears all labels
  have pick : ∀ k : ℕ, ∃ y : Fin n → Fin n → ℝ, ∀ i, Lot (y i) ∧ y i ∈ A i ∧
      ∀ j, dist (y i) (y j) ≤ (1 - (n : ℝ)⁻¹) ^ k := fun k => by
    have h1 := sperner (L := L) (fun x hx => ⟨_, hL x hx, (h x hx).choose_spec.2⟩) k n le_rfl
    have h2 := fine (n := n) k (corner_length (n := n) n) zero_le_one fun v hv w hw => by
      obtain ⟨i, _, rfl⟩ := corner_mem hv
      obtain ⟨j, _, rfl⟩ := corner_mem hw
      exact vert_dist i j
    obtain ⟨t, ht, hp⟩ : ∃ t : List (Fin n → ℝ), (t.length = n ∧ (∀ K : Set (Fin n → ℝ), Convex ℝ K → (∀ v ∈ corner n n, v ∈ K) →
        ∀ v ∈ t, v ∈ K) ∧ ∀ v ∈ t, ∀ w ∈ t, dist v w ≤ (1 - (n : ℝ)⁻¹) ^ k * 1) ∧
        (t.map L).Perm (List.range n) := by
      by_contra hcon
      push Not at hcon
      rw [lin_zero (φ := ind L (List.range n)) (fun t ht => ite_eq_right (hcon t ht)) h2] at h1
      exact zero_ne_one h1
    have lot : ∀ v ∈ t, Lot v := ht.2.1 {x | Lot x} lot_convex fun v hv => by
      obtain ⟨i, hi, rfl⟩ := corner_mem hv; exact vert_lot hi
    have lab : ∀ i : Fin n, ∃ v ∈ t, L v = i := fun i =>
      List.mem_map.1 (hp.symm.subset (List.mem_range.2 i.2))
    choose y hy hyL using lab
    have mem : ∀ i, y i ∈ A i := fun i => by
      have e : (h (y i) (lot _ (hy i))).choose = i := Fin.ext ((hL _ (lot _ (hy i))).symm.trans (hyL i))
      have h3 := (h (y i) (lot _ (hy i))).choose_spec.1
      rwa [e] at h3
    exact ⟨y, fun i => ⟨lot _ (hy i), mem i, fun j => by simpa using ht.2.2 _ (hy i) _ (hy j)⟩⟩
  choose y hy using pick
  obtain ⟨x, hx, φ, hφ, hlim⟩ := lot_compact.tendsto_subseq fun k => (hy k ⟨0, hn⟩).1
  refine ⟨x, hx, fun i => ?_⟩
  have h0 : Tendsto (fun k => (1 - (n : ℝ)⁻¹) ^ φ k) atTop (𝓝 0) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [inv_le_one_of_one_le₀ hn1])
      (by have : 0 < (n : ℝ)⁻¹ := by positivity
          linarith)).comp hφ.tendsto_atTop
  have h1 : Tendsto (fun k => y (φ k) i) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_dist hlim (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h0)
    exact (hy (φ k) ⟨0, hn⟩).2.2 i
  exact (hA i).mem_of_tendsto h1 (Eventually.of_forall fun k => (hy (φ k) i).2.1)

variable {C : Type*} [Fintype C]

/-- **The covering lemma.** If every lottery x lies in some A_a with x_a ≠ 0, the A_a closed, then some lottery lies
in all of them. -/
theorem cover [Nonempty C] {A : C → Set (C → ℝ)} (hA : ∀ a, IsClosed (A a))
    (h : ∀ x, Lot x → ∃ a, x ∈ A a ∧ x a ≠ 0) : ∃ x, Lot x ∧ ∀ a, x ∈ A a := by
  let e := Fintype.equivFin C
  have hlot : ∀ x : Fin (Fintype.card C) → ℝ, Lot x → Lot (x ∘ e) := fun x hx =>
    ⟨fun a => hx.1 _, (Equiv.sum_comp e x).trans hx.2⟩
  obtain ⟨x, hx, hxA⟩ := cover_fin Fintype.card_pos (A := fun i => {x | x ∘ e ∈ A (e.symm i)})
    (fun i => (hA _).preimage (by fun_prop)) fun x hx => by
      obtain ⟨a, ha, h0⟩ := h _ (hlot x hx)
      exact ⟨e a, by simpa using ha, h0⟩
  exact ⟨x ∘ e, hlot x hx, fun a => by simpa using hxA (e a)⟩

/-- **Symmetric equilibrium**: for continuous W some lottery p has W_a(p) ≤ Σ_b p_b W_b(p) for every a. -/
theorem equilibrium [Nonempty C] {W : C → (C → ℝ) → ℝ} (hW : ∀ a, ContinuousOn (W a) {x | Lot x}) :
    ∃ p, Lot p ∧ ∀ a, W a p ≤ ∑ b, p b * W b p := by
  have hcl := (lot_compact (C := C)).isClosed
  suffices h : ∃ p, Lot p ∧ ∀ a, p ∈ {p ∈ {x : C → ℝ | Lot x} | W a p ≤ ∑ b, p b * W b p} from
    h.imp fun p hp => ⟨hp.1, fun a => (hp.2 a).2⟩
  refine cover (fun a => hcl.isClosed_le (hW a)
    (continuousOn_finsetSum _ fun b _ => (continuous_apply b).continuousOn.mul (hW b))) fun x hx => ?_
  simp only [Set.mem_ofPred_eq, hx, true_and]
  -- not everything that is drawn can be above the average
  by_contra hcon
  push Not at hcon
  have h1 : ∑ b, x b * (∑ c, x c * W c x) < ∑ b, x b * W b x := by
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
      by_contra h0
      push Not at h0
      have := hx.2
      simp [h0] at this
    refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ a, ?_⟩
    · by_cases hb : x b = 0
      · simp [hb]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (by by_contra h2; exact hb (hcon b (not_lt.1 h2)))) (hx.1 b)
    · exact mul_lt_mul_of_pos_left (by by_contra h2; exact ha (hcon a (not_lt.1 h2)))
        (lt_of_le_of_ne (hx.1 a) (Ne.symm ha))
  rw [← sum_mul, hx.2, one_mul] at h1
  exact lt_irrefl _ h1

/-- **Brouwer's theorem for the simplex.** -/
theorem brouwer [Nonempty C] {f : (C → ℝ) → C → ℝ} (hf : ContinuousOn f {x | Lot x}) (h : ∀ x, Lot x → Lot (f x)) :
    ∃ x, Lot x ∧ f x = x := by
  obtain ⟨x, hx, hle'⟩ := cover (A := fun a => {x ∈ {x : C → ℝ | Lot x} | f x a ≤ x a})
    (fun a => (lot_compact (C := C)).isClosed.isClosed_le (continuousOn_pi.1 hf a)
      (continuous_apply a).continuousOn) fun x hx => by
      simp only [Set.mem_ofPred_eq, hx, true_and]
      by_contra hcon
      push Not at hcon
      have h1 : ∀ a, x a ≤ f x a := fun a => by
        by_contra h2
        have h3 := hcon a (le_of_lt (not_le.1 h2))
        exact h2 (h3 ▸ (h x hx).1 a)
      have h2 : ∀ a, f x a = x a := fun a => by
        have h3 := (sum_eq_sum_iff_of_le fun a _ => h1 a).1 (hx.2.trans (h x hx).2.symm)
        exact (h3 a (mem_univ a)).symm
      have h4 : ∀ a, x a = 0 := fun a => hcon a (h2 a).le
      have := hx.2
      simp [h4] at this
  have hle : ∀ a, f x a ≤ x a := fun a => (hle' a).2
  refine ⟨x, hx, funext fun a => ?_⟩
  exact (sum_eq_sum_iff_of_le fun a _ => hle a).1 ((h x hx).2.trans hx.2.symm) a (mem_univ a)

end SimplexCover
