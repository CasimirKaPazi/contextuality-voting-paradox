/-
  Propositions 7 (b) and 8 of *Equality of Voters and Alternatives*
  (`notes/equality-of-voters-and-alternatives.md`, Section 5 and Appendix B):
  ties of maximal lotteries and Pfaffians. Part (a) of Proposition 8 is in
  `Pfaffian.lean`.

  Setting. `pfS G S` is the Pfaffian of the margins among S in some fixed order
  (`ord`); another order changes it at most by a sign that does not depend on the
  margins (`pf_range`). `vE E G` is the vector v^E of Proposition 8 as a function
  on all candidates and `pE E G` the lottery p^E, in the fixed order of E.

  * `ker_zero'`: if the Pfaffian of an even set does not vanish, the kernel of its
    margins is zero. This is all that is used of the relation between Pfaffians
    and determinants.
  * `prop7b`: Proposition 7 (b).
  * `prop8b_order`: Proposition 8 (b), for any order of the candidates; `prop8b` the
    same for the fixed order. `prop8c`: Proposition 8 (c).
  * `exists_good`: Step 1 of Appendix B, away from the walls.
  * `prop8d`: Proposition 8 (d). `Side` collects what holds for the set on one
    side of the wall: its shape, that p^E is maximal at the wall and continuous
    there, and that it is the unique maximal lottery near the wall on that side.

  A difference in the proof of (d). Near the wall the signs of all even Pfaffians
  but that of S are fixed. So the sets for which the conditions of (b) hold depend
  only on the side, and there is one on each (`exists_side_set`); both sides occur,
  since the Pfaffian of S is linear in each margin with a coefficient that is not
  zero (`pfS_bump`). Each of the two sets involves S, since otherwise its
  conditions would hold at the wall, where the lottery is not unique. The
  endpoints of the segment are then identified by the condition that each of
  them satisfies with equality. The note goes from the endpoints to the sides.
-/

module

public import Mathlib
public import MaximalLotteries
public import Pfaffian

@[expose] public section

open Finset Filter Topology

namespace PfaffianLotteries

open ClonesMaximal MaximalLotteries Pfaffian

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Pfaffians of sets -/

/-- The members of S in some fixed order. -/
noncomputable def ord (S : Finset α) (i : Fin S.card) : α := (S.equivFin.symm i).val

/-- The Pfaffian of the margins among S, in that order. -/
noncomputable def pfS (G : α → α → ℝ) (S : Finset α) : ℝ := pf G S.card (ord S)

omit [Fintype α] [DecidableEq α] in
lemma pf_congr {G G' : α → α → ℝ} : ∀ {n : ℕ} (e : Fin n → α),
    (∀ i j, G (e i) (e j) = G' (e i) (e j)) → pf G n e = pf G' n e
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n + 2, e, h => by
    rw [pf, pf]
    refine sum_congr rfl fun i _ => ?_
    rw [h, pf_congr _ fun a b => h _ _]

omit [Fintype α] [DecidableEq α] in
lemma pf_cont : ∀ {n : ℕ} (e : Fin n → α), Continuous fun G : α → α → ℝ => pf G n e
  | 0, _ => continuous_const
  | 1, _ => continuous_const
  | n + 2, e => by
    simp only [pf]
    refine continuous_finsetSum _ fun i _ => continuous_const.mul (Continuous.mul ?_ (pf_cont _))
    exact (continuous_apply _).comp (continuous_apply _)

omit [Fintype α] [DecidableEq α] in
lemma pfS_cont (S : Finset α) : Continuous fun G : α → α → ℝ => pfS G S := pf_cont _

omit [Fintype α] [DecidableEq α] in
lemma pfS_congr {G G' : α → α → ℝ} {S : Finset α} (h : ∀ x ∈ S, ∀ y ∈ S, G x y = G' x y) :
    pfS G S = pfS G' S :=
  pf_congr _ fun i j => h _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2

omit [Fintype α] [DecidableEq α] in
lemma pfS_empty (G : α → α → ℝ) : pfS G ∅ = 1 := rfl

/-- Any order of S gives the Pfaffian up to a sign that does not depend on the
    margins. -/
lemma pf_range {n : ℕ} {e : Fin n → α} (he : Function.Injective e) {S : Finset α}
    (hS : univ.image e = S) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ G : α → α → ℝ, Skew G → pf G n e = s * pfS G S := by
  have hn : n = S.card := by rw [← hS, card_image_of_injective _ he, card_univ, Fintype.card_fin]
  subst hn
  have hmem : ∀ i, e i ∈ S := fun i => by rw [← hS]; exact mem_image_of_mem e (mem_univ i)
  let f : Fin S.card → Fin S.card := fun i => S.equivFin ⟨e i, hmem i⟩
  have hf : Function.Injective f := fun i j h => he (congrArg Subtype.val (S.equivFin.injective h))
  let σ : Equiv.Perm (Fin S.card) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hσ : e = ord S ∘ σ := by
    funext i
    simp [ord, σ, f]
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℝ), ?_, fun G hG => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · conv_lhs => rw [hσ]
    exact pf_perm hG _ σ

/-- **The vector v^E** of an odd set E, as a function on all candidates: its
    coordinates and its margins are Pfaffians of even sets, up to signs that do
    not depend on the margins. -/
lemma exists_vec {E : Finset α} (hE : Odd E.card) : ∃ v : (α → α → ℝ) → α → ℝ,
    (∀ x, Continuous fun G => v G x) ∧ (∀ G x, x ∉ E → v G x = 0) ∧
    (∀ x ∈ E, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ G, Skew G → v G x = s * pfS G (E.erase x)) ∧
    (∀ y, y ∉ E → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ G, Skew G →
      ∑ x, v G x * G x y = s * pfS G (insert y E)) ∧
    ∀ G, Skew G → ∀ y ∈ E, ∑ x, v G x * G x y = 0 := by
  obtain ⟨k, hk⟩ := hE
  let e : Fin (2 * k + 1) → α := fun j => ord E (j.cast hk.symm)
  have he : Function.Injective e := fun i j h => by
    have := E.equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hmem : ∀ j, e j ∈ E := fun j => (E.equivFin.symm _).2
  have hsurj : ∀ x ∈ E, ∃ j, e j = x := fun x hx =>
    ⟨(E.equivFin ⟨x, hx⟩).cast hk, by simp [e, ord]⟩
  have hv : ∀ (G : α → α → ℝ) (f : α → ℝ), ∑ x, (∑ j, if e j = x then vec G e j else 0) * f x =
      ∑ j, vec G e j * f (e j) := by
    intro G f
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp
  refine ⟨fun G x => ∑ j, if e j = x then vec G e j else 0, fun x => ?_, fun G x hx => ?_,
    fun x hx => ?_, fun y hy => ?_, fun G hG y hy => ?_⟩
  · refine continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact continuous_const.mul (pf_cont _)
    · exact continuous_const
  · exact sum_eq_zero fun j _ => ite_eq_right fun h => hx (by rw [← h]; exact hmem j)
  · obtain ⟨j, rfl⟩ := hsurj x hx
    have hr : univ.image (fun i => e (j.succAbove i)) = E.erase (e j) := by
      ext y
      simp only [mem_image, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨fun h => Fin.succAbove_ne j i (he h), hmem _⟩
      · rintro ⟨hy, hyE⟩
        obtain ⟨i, rfl⟩ := hsurj y hyE
        obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from fun h => hy (by rw [h]))
        exact ⟨i', rfl⟩
    obtain ⟨s, hs, h⟩ := pf_range (he.comp Fin.succAbove_right_injective) hr
    refine ⟨(-1) ^ (j : ℕ) * s, ?_, fun G hG => ?_⟩
    · rcases neg_one_pow_eq_or ℝ (j : ℕ) with h1 | h1 <;> rcases hs with rfl | rfl <;> simp [h1]
    · show (∑ i, if e i = e j then vec G e i else 0) = _
      rw [sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (he h)) (by simp),
        ite_eq_left rfl, vec, mul_assoc, ← h G hG]
      rfl
  · have hinj : Function.Injective (Fin.snoc e y : Fin (2 * k + 2) → α) := by
      rw [Fin.snoc_injective_iff]
      exact ⟨he, fun ⟨j, hj⟩ => hy (hj ▸ hmem j)⟩
    have hr : univ.image (Fin.snoc e y : Fin (2 * k + 2) → α) = insert y E := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i => ?_) i
        · left; simp
        · right; simpa using hmem i
      · rintro (rfl | hx)
        · exact ⟨Fin.last _, by simp⟩
        · obtain ⟨j, rfl⟩ := hsurj x hx
          exact ⟨j.castSucc, by simp⟩
    obtain ⟨s, hs, h⟩ := pf_range hinj hr
    exact ⟨s, hs, fun G hG => by rw [hv G fun x => G x y, prop8a hG, h G hG]⟩
  · obtain ⟨j, rfl⟩ := hsurj y hy
    rw [hv G fun x => G x (e j), prop8a_ker hG]

open Classical in
/-- The vector v^E, chosen once for every odd set. -/
noncomputable def vE (E : Finset α) : (α → α → ℝ) → α → ℝ :=
  if h : Odd E.card then (exists_vec h).choose else fun _ _ => 0

lemma vE_spec {E : Finset α} (hE : Odd E.card) :
    (∀ x, Continuous fun G => vE E G x) ∧ (∀ G x, x ∉ E → vE E G x = 0) ∧
    (∀ x ∈ E, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ G, Skew G → vE E G x = s * pfS G (E.erase x)) ∧
    (∀ y, y ∉ E → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ G, Skew G →
      ∑ x, vE E G x * G x y = s * pfS G (insert y E)) ∧
    ∀ G, Skew G → ∀ y ∈ E, ∑ x, vE E G x * G x y = 0 := by
  rw [vE, dite_eq_left hE]
  exact (exists_vec hE).choose_spec

/-- The lottery p^E. -/
noncomputable def pE (E : Finset α) (G : α → α → ℝ) (x : α) : ℝ := vE E G x / ∑ y, vE E G y

omit [Fintype α] in
lemma odd_erase {S : Finset α} (hS : Even S.card) {x : α} (hx : x ∈ S) : Odd (S.erase x).card := by
  have h1 := card_erase_add_one hx
  obtain ⟨k, hk⟩ := hS
  exact ⟨k - 1, by omega⟩

omit [Fintype α] in
lemma even_erase {S : Finset α} (hS : Odd S.card) {x : α} (hx : x ∈ S) : Even (S.erase x).card := by
  have h1 := card_erase_add_one hx
  obtain ⟨k, hk⟩ := hS
  exact ⟨k, by omega⟩

omit [Fintype α] in
lemma even_insert {S : Finset α} (hS : Odd S.card) {x : α} (hx : x ∉ S) : Even (insert x S).card := by
  rw [card_insert_of_notMem hx]; exact hS.add_one

lemma sgn_ne {s c : ℝ} (hs : s = 1 ∨ s = -1) (hc : c ≠ 0) : s * c ≠ 0 := by
  rcases hs with rfl | rfl <;> simpa

/-- **The kernel.** If the Pfaffian of an even set does not vanish, only the zero
    vector on the set lies in the kernel of its margins. -/
theorem ker_zero' {G : α → α → ℝ} (hG : Skew G) {S : Finset α} (hS : Even S.card)
    (hpf : pfS G S ≠ 0) {z : α → ℝ} (hout : ∀ x, x ∉ S → z x = 0)
    (hk : ∀ y ∈ S, ∑ x, z x * G x y = 0) : ∀ x, z x = 0 := by
  intro x
  by_cases hx : x ∈ S
  swap
  · exact hout x hx
  obtain ⟨-, h1, -, h2, h3⟩ := vE_spec (odd_erase hS hx)
  obtain ⟨s, hs, h4⟩ := h2 x (notMem_erase x S)
  have h5 := h4 G hG
  rw [insert_erase hx] at h5
  have e1 : ∑ y, z y * ∑ a, vE (S.erase x) G a * G a y = 0 := by
    have : ∑ y, z y * ∑ a, vE (S.erase x) G a * G a y =
        - ∑ a, vE (S.erase x) G a * ∑ y, z y * G y a := by
      simp only [mul_sum, ← sum_neg_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => by rw [hG a y]; ring
    rw [this, neg_eq_zero]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : a ∈ S
    · rw [hk a ha, mul_zero]
    · rw [h1 G a fun h => ha (mem_of_mem_erase h), zero_mul]
  rw [sum_eq_single x (fun y _ hy => ?_) (by simp), h5] at e1
  · exact (mul_eq_zero.1 e1).resolve_right (sgn_ne hs hpf)
  · by_cases hyS : y ∈ S
    · rw [h3 G hG y (mem_erase.2 ⟨hy, hyS⟩), mul_zero]
    · rw [hout y hyS, zero_mul]

/-- **Proposition 8 (c).** If the Pfaffian of the even set S vanishes, the vector
    of S without z lies in the kernel of the margins among S. -/
theorem prop8c {G : α → α → ℝ} (hG : Skew G) {S : Finset α} (hS : Even S.card)
    (hpf : pfS G S = 0) {z : α} (hz : z ∈ S) {y : α} (hy : y ∈ S) :
    ∑ x, vE (S.erase z) G x * G x y = 0 := by
  obtain ⟨-, -, -, h2, h3⟩ := vE_spec (odd_erase hS hz)
  by_cases hyz : y = z
  · subst hyz
    obtain ⟨s, -, h4⟩ := h2 y (notMem_erase y S)
    rw [h4 G hG, insert_erase hy, hpf, mul_zero]
  · exact h3 G hG y (mem_erase.2 ⟨hyz, hy⟩)

/-! ### Two different maximal lotteries -/

/-- The candidates that one of two lotteries uses. -/
noncomputable def supp (p q : α → ℝ) : Finset α := univ.filter fun y => 0 < p y ∨ 0 < q y

omit [DecidableEq α] in
lemma supp_out {G : α → α → ℝ} {p q : α → ℝ} (hp : IsMaxL G p) (hq : IsMaxL G q) {x : α}
    (hx : x ∉ supp p q) : p x = 0 ∧ q x = 0 := by
  simp only [supp, mem_filter, mem_univ, true_and, not_or, not_lt] at hx
  exact ⟨le_antisymm hx.1 (hp.1 x), le_antisymm hx.2 (hq.1 x)⟩

omit [DecidableEq α] in
lemma supp_ker {G : α → α → ℝ} (hG : Skew G) {p q : α → ℝ} (hp : IsMaxL G p) (hq : IsMaxL G q)
    {y : α} (hy : y ∈ supp p q) : ∑ x, p x * G x y = 0 ∧ ∑ x, q x * G x y = 0 := by
  rcases (mem_filter.1 hy).2 with h | h
  · exact ⟨zero_of_pos hG hp h, vanish_of_max hG hq hp h⟩
  · exact ⟨vanish_of_max hG hp hq h, zero_of_pos hG hq h⟩

omit [DecidableEq α] in
/-- A combination of two different maximal lotteries that vanishes at e. -/
lemma exists_comb {G : α → α → ℝ} {p q : α → ℝ} (hp : IsMaxL G p) (hq : IsMaxL G q) (hpq : p ≠ q)
    {e : α} (he : e ∈ supp p q) : (∃ x, q e * p x - p e * q x ≠ 0) ∧ q e * p e - p e * q e = 0 := by
  refine ⟨?_, by ring⟩
  by_contra h
  push Not at h
  have h1 : q e * ∑ x, p x - p e * ∑ x, q x = 0 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_eq_zero fun x _ => h x
  rw [hp.2.1, hq.2.1] at h1
  have h2 : q e = p e := by linarith
  have h3 : 0 < p e := by rcases (mem_filter.1 he).2 with h | h <;> linarith
  refine hpq (funext fun x => ?_)
  have h4 := h x
  rw [h2] at h4
  have : p e * (p x - q x) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_left h3.ne']

omit [DecidableEq α] in
lemma exists_supp {G : α → α → ℝ} {p q : α → ℝ} (hp : IsMaxL G p) : ∃ e, e ∈ supp p q ∧ 0 < p e := by
  by_contra h
  push Not at h
  have : ∑ x, p x = 0 := sum_eq_zero fun x _ => by
    by_contra hx
    have h1 : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hx)
    exact absurd h1 (not_lt.2 (h x (mem_filter.2 ⟨mem_univ x, Or.inl h1⟩)))
  linarith [hp.2.1]

/-- The kernel of a set that carries two different maximal lotteries. -/
lemma pf_comb {G : α → α → ℝ} (hG : Skew G) {p q : α → ℝ} (hp : IsMaxL G p) (hq : IsMaxL G q)
    (hpq : p ≠ q) (hodd : Odd (supp p q).card) {e : α} (he : e ∈ supp p q) :
    pfS G ((supp p q).erase e) = 0 := by
  by_contra hpf
  obtain ⟨⟨x, hx⟩, h0⟩ := exists_comb hp hq hpq he
  refine hx (ker_zero' hG (even_erase hodd he) hpf (z := fun x => q e * p x - p e * q x)
    (fun y hy => ?_) (fun y hy => ?_) x)
  · by_cases hye : y = e
    · subst hye; exact h0
    · obtain ⟨h1, h2⟩ := supp_out hp hq fun h => hy (mem_erase.2 ⟨hye, h⟩)
      rw [h1, h2]; ring
  · obtain ⟨h1, h2⟩ := supp_ker hG hp hq (mem_of_mem_erase hy)
    have : ∑ x, (q e * p x - p e * q x) * G x y =
        q e * ∑ x, p x * G x y - p e * ∑ x, q x * G x y := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [this, h1, h2]; ring

lemma pf_even {G : α → α → ℝ} (hG : Skew G) {p q : α → ℝ} (hp : IsMaxL G p) (hq : IsMaxL G q)
    (heven : Even (supp p q).card) : pfS G (supp p q) = 0 := by
  by_contra hpf
  obtain ⟨e, -, he⟩ := exists_supp (q := q) hp
  exact he.ne' (ker_zero' hG heven hpf (fun x hx => (supp_out hp hq hx).1)
    (fun y hy => (supp_ker hG hp hq hy).1) e)

/-- **Proposition 7 (b).** If the maximal lottery is not unique, two independent
    vectors lie in the kernel of the margins among the essential candidates, and
    the Pfaffian of some nonempty even set of essential candidates is zero. -/
theorem prop7b {G : α → α → ℝ} (hG : Skew G) {p q : α → ℝ} (hp : IsMaxL G p) (hq : IsMaxL G q)
    (hpq : p ≠ q) :
    (LinearIndependent ℝ ![p, q] ∧ ∀ y, Essential G y →
      ∑ x, p x * G x y = 0 ∧ ∑ x, q x * G x y = 0) ∧
    ∃ S : Finset α, Even S.card ∧ S.Nonempty ∧ (∀ x ∈ S, Essential G x) ∧ pfS G S = 0 := by
  have hess : ∀ x ∈ supp p q, Essential G x := fun x hx => by
    rcases (mem_filter.1 hx).2 with h | h
    · exact ⟨p, hp, h⟩
    · exact ⟨q, hq, h⟩
  have hne : ∀ S : Finset α, pfS G S = 0 → S.Nonempty := fun S h => by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    rw [h', pfS_empty] at h
    exact one_ne_zero h
  refine ⟨⟨?_, fun y ⟨ρ, hρ, hy⟩ => ⟨vanish_of_max hG hp hρ hy, vanish_of_max hG hq hρ hy⟩⟩, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : s * ∑ x, p x + t * ∑ x, q x = 0 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_eq_zero fun x _ => congrFun hst x
    rw [hp.2.1, hq.2.1] at h1
    have ht : t = -s := by linarith
    by_cases hs : s = 0
    · exact ⟨hs, by rw [ht, hs, neg_zero]⟩
    · exfalso
      refine hpq (funext fun x => ?_)
      have h2 := congrFun hst x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ht] at h2
      have : s * (p x - q x) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hs]
  · rcases Nat.even_or_odd (supp p q).card with h | h
    · have := pf_even hG hp hq h
      exact ⟨_, h, hne _ this, hess, this⟩
    · obtain ⟨e, he, -⟩ := exists_supp (q := q) hp
      have := pf_comb hG hp hq hpq h he
      exact ⟨_, even_erase h he, hne _ this, fun x hx => hess x (mem_of_mem_erase hx), this⟩

/-! ### Proposition 8 (b) -/

/-- The conditions of Proposition 8 (b), with c the common sign. -/
def GoodS (E : Finset α) (G : α → α → ℝ) (c : ℝ) : Prop :=
  (∀ x ∈ E, 0 < c * vE E G x) ∧ ∀ y, y ∉ E → 0 < c * ∑ x, vE E G x * G x y

/-- The coordinates v_j are all positive or all negative, and the margins
    against the candidates outside E have their sign. -/
def Good (E : Finset α) (G : α → α → ℝ) : Prop := GoodS E G 1 ∨ GoodS E G (-1)

lemma Good.sign {E : Finset α} {G : α → α → ℝ} (h : Good E G) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ GoodS E G c :=
  h.elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨-1, Or.inr rfl, h⟩

lemma good_of {E : Finset α} {G : α → α → ℝ} {c : ℝ} (hc : c = 1 ∨ c = -1) (h : GoodS E G c) :
    Good E G := by
  rcases hc with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

omit [DecidableEq α] in
/-- With weak signs, and one coordinate not zero, v normalised is a maximal
    lottery, for a vector v on E in the kernel of the margins among E. -/
lemma max_of_vec {E : Finset α} {G : α → α → ℝ} {v : α → ℝ} (h4 : ∀ x, x ∉ E → v x = 0)
    (h5 : ∀ y ∈ E, ∑ x, v x * G x y = 0) {c : ℝ} (h1 : ∀ x ∈ E, 0 ≤ c * v x)
    (h2 : ∃ x ∈ E, 0 < c * v x) (h3 : ∀ y, y ∉ E → 0 ≤ c * ∑ x, v x * G x y) :
    IsMaxL G (fun x => v x / ∑ y, v y) ∧ 0 < c * ∑ x, v x := by
  have hnn : ∀ x, 0 ≤ c * v x := fun x => by
    by_cases hx : x ∈ E
    · exact h1 x hx
    · rw [h4 x hx, mul_zero]
  have hs : 0 < c * ∑ x, v x := by
    obtain ⟨x, -, hx⟩ := h2
    rw [mul_sum]
    exact sum_pos' (fun x _ => hnn x) ⟨x, mem_univ x, hx⟩
  have hc : c ≠ 0 := fun h => by rw [h, zero_mul] at hs; exact lt_irrefl _ hs
  have hs0 : ∑ x, v x ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact lt_irrefl _ hs
  have hdiv : ∀ a : ℝ, a / ∑ x, v x = (c * a) / (c * ∑ x, v x) := fun a =>
    (mul_div_mul_left _ _ hc).symm
  refine ⟨⟨fun x => ?_, ?_, fun y => ?_⟩, hs⟩
  · simp only [hdiv]; exact div_nonneg (hnn x) hs.le
  · rw [← sum_div, div_self hs0]
  · have : ∑ x, v x / (∑ y, v y) * G x y = (∑ x, v x * G x y) / ∑ x, v x := by
      rw [sum_div]; exact sum_congr rfl fun x _ => by ring
    rw [this, hdiv]
    refine div_nonneg ?_ hs.le
    by_cases hy : y ∈ E
    · rw [h5 y hy, mul_zero]
    · exact h3 y hy

/-- Proposition 8 (b) for a vector v on E in the kernel of the margins among E,
    one coordinate of which is a Pfaffian of E without that candidate. -/
lemma unique_of_vec {E : Finset α} (hE : Odd E.card) {G : α → α → ℝ} (hG : Skew G) {v : α → ℝ}
    (h4 : ∀ x, x ∉ E → v x = 0) (h6 : ∀ y ∈ E, ∑ x, v x * G x y = 0)
    (h5 : ∀ x ∈ E, ∃ s : ℝ, v x = s * pfS G (E.erase x)) {c : ℝ} (h1 : ∀ x ∈ E, 0 < c * v x)
    (h2 : ∀ y, y ∉ E → 0 < c * ∑ x, v x * G x y) (σ : α → ℝ) :
    IsMaxL G σ ↔ σ = fun x => v x / ∑ y, v y := by
  obtain ⟨e, he⟩ : E.Nonempty := card_pos.1 hE.pos
  obtain ⟨hp, hs⟩ := max_of_vec h4 h6 (fun x hx => (h1 x hx).le) ⟨e, he, h1 e he⟩
    fun y hy => (h2 y hy).le
  have hs0 : ∑ x, v x ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact lt_irrefl _ hs
  set p : α → ℝ := fun x => v x / ∑ y, v y with hpdef
  constructor
  swap
  · rintro rfl; exact hp
  intro hσ
  by_contra hne
  have hmar : ∀ y, ∑ x, p x * G x y = (∑ x, v x * G x y) / ∑ x, v x := fun y => by
    rw [sum_div]; exact sum_congr rfl fun x _ => by simp only [hpdef]; ring
  -- σ gives probability only to E
  have hsub : ∀ y, y ∉ E → σ y = 0 := fun y hy => by
    by_contra hy0
    have h7 := vanish_of_max hG hp hσ (lt_of_le_of_ne (hσ.1 y) (Ne.symm hy0))
    rw [hmar, div_eq_zero_iff] at h7
    have := h2 y hy
    rw [h7.resolve_right hs0, mul_zero] at this
    exact lt_irrefl _ this
  have hpos : ∀ x ∈ E, 0 < p x := fun x hx => by
    refine lt_of_le_of_ne (hp.1 x) fun h0 => ?_
    have h7 : v x = 0 := (div_eq_zero_iff.1 h0.symm).resolve_right hs0
    have := h1 x hx
    rw [h7, mul_zero] at this
    exact lt_irrefl _ this
  have hsupp : supp p σ = E := by
    ext x
    simp only [supp, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_contra hx
      rcases h with h | h
      · simp only [hpdef, h4 x hx, zero_div] at h; exact lt_irrefl _ h
      · rw [hsub x hx] at h; exact lt_irrefl _ h
    · exact fun hx => Or.inl (hpos x hx)
  have h8 := pf_comb hG hp hσ (Ne.symm hne) (by rw [hsupp]; exact hE) (by rw [hsupp]; exact he)
  rw [hsupp] at h8
  obtain ⟨s, h9⟩ := h5 e he
  have := h1 e he
  rw [h9, h8, mul_zero, mul_zero] at this
  exact lt_irrefl _ this

/-- The same for p^E. -/
lemma pE_max {E : Finset α} (hE : Odd E.card) {G : α → α → ℝ} (hG : Skew G) {c : ℝ}
    (h1 : ∀ x ∈ E, 0 ≤ c * vE E G x) (h2 : ∃ x ∈ E, 0 < c * vE E G x)
    (h3 : ∀ y, y ∉ E → 0 ≤ c * ∑ x, vE E G x * G x y) :
    IsMaxL G (pE E G) ∧ 0 < c * ∑ x, vE E G x := by
  obtain ⟨-, h4, -, -, h5⟩ := vE_spec hE
  exact max_of_vec (h4 G) (h5 G hG) h1 h2 h3

/-- Proposition 8 (b) for the fixed order of every set. -/
theorem prop8b {E : Finset α} (hE : Odd E.card) {G : α → α → ℝ} (hG : Skew G) (h : Good E G)
    (σ : α → ℝ) : IsMaxL G σ ↔ σ = pE E G := by
  obtain ⟨c, -, h1, h2⟩ := h.sign
  obtain ⟨-, h4, h5, -, h6⟩ := vE_spec hE
  exact unique_of_vec hE hG (h4 G) (h6 G hG) (fun x hx => by
    obtain ⟨s, -, h7⟩ := h5 x hx; exact ⟨s, h7 G hG⟩) h1 h2 σ

/-- **Proposition 8 (b)**, for candidates e 0, …, e (2k) in any order. If the v_j
    are all positive (c = 1) or all negative (c = −1), and for every other
    candidate y the Pfaffian of (a) has their sign, the lottery v_j / Σ v is the
    unique maximal lottery. -/
theorem prop8b_order {k : ℕ} {e : Fin (2 * k + 1) → α} (he : Function.Injective e)
    {G : α → α → ℝ} (hG : Skew G) {c : ℝ} (h1 : ∀ j, 0 < c * vec G e j)
    (h2 : ∀ y, (∀ j, e j ≠ y) →
      0 < c * pf G (2 * k + 2) (Fin.snoc e y : Fin (2 * k + 2) → α)) (σ : α → ℝ) :
    IsMaxL G σ ↔ (∀ j, σ (e j) = vec G e j / ∑ i, vec G e i) ∧ ∀ y, (∀ j, e j ≠ y) → σ y = 0 := by
  let v : α → ℝ := fun x => ∑ j, if e j = x then vec G e j else 0
  have hv : ∀ j, v (e j) = vec G e j := fun j => by
    show (∑ i, if e i = e j then vec G e i else 0) = _
    rw [sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (he h)) (by simp), ite_eq_left rfl]
  have hv0 : ∀ y, (∀ j, e j ≠ y) → v y = 0 := fun y hy =>
    sum_eq_zero fun j _ => ite_eq_right (hy j)
  have hsum : ∀ f : α → ℝ, ∑ x, v x * f x = ∑ j, vec G e j * f (e j) := fun f => by
    simp only [v, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp
  have hmem : ∀ x, x ∈ univ.image e ↔ ∃ j, e j = x := fun x => by simp
  have hE : Odd (univ.image e).card := by
    rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]; exact ⟨k, rfl⟩
  have htot : ∑ x, v x = ∑ j, vec G e j := by simpa using hsum fun _ => 1
  have key := unique_of_vec hE hG (v := v) (c := c)
    (fun x hx => hv0 x fun j h => hx ((hmem x).2 ⟨j, h⟩))
    (fun y hy => by obtain ⟨j, rfl⟩ := (hmem y).1 hy; rw [hsum fun x => G x (e j), prop8a_ker hG])
    (fun x hx => by
      obtain ⟨j, rfl⟩ := (hmem x).1 hx
      have hr : univ.image (fun i => e (j.succAbove i)) = (univ.image e).erase (e j) := by
        ext y
        simp only [mem_image, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨fun h => Fin.succAbove_ne j i (he h), _, rfl⟩
        · rintro ⟨hy, i, rfl⟩
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from fun h => hy (by rw [h]))
          exact ⟨i', rfl⟩
      obtain ⟨s, -, h⟩ := pf_range (he.comp Fin.succAbove_right_injective) hr
      refine ⟨(-1) ^ (j : ℕ) * s, ?_⟩
      rw [hv, vec, mul_assoc, ← h G hG]
      rfl)
    (fun x hx => by obtain ⟨j, rfl⟩ := (hmem x).1 hx; rw [hv]; exact h1 j)
    (fun y hy => by
      rw [hsum fun x => G x y, prop8a hG]
      exact h2 y fun j h => hy ((hmem y).2 ⟨j, h⟩)) σ
  rw [key, htot]
  constructor
  · rintro rfl
    exact ⟨fun j => by simp only [hv], fun y hy => by simp only [hv0 y hy, zero_div]⟩
  · rintro ⟨h3, h4⟩
    funext x
    by_cases hx : ∃ j, e j = x
    · obtain ⟨j, rfl⟩ := hx; rw [h3, hv]
    · push Not at hx
      rw [h4 x hx, hv0 x hx, zero_div]

/-- **Away from the walls** (Appendix B, Step 1): if no even Pfaffian vanishes,
    the conditions of Proposition 8 (b) hold for an odd set. -/
theorem exists_good [Nonempty α] {G : α → α → ℝ} (hG : Skew G)
    (hpf : ∀ S : Finset α, Even S.card → pfS G S ≠ 0) : ∃ E : Finset α, Odd E.card ∧ Good E G := by
  obtain ⟨p, hp⟩ := exists_maxL hG
  set E := supp p p
  have hmem : ∀ x, x ∈ E ↔ 0 < p x := fun x => by simp [E, supp]
  have hE : Odd E.card := by
    rcases Nat.even_or_odd E.card with h | h
    · exact absurd (pf_even hG hp hp h) (hpf _ h)
    · exact h
  refine ⟨E, hE, ?_⟩
  obtain ⟨-, h4, h5, h7, h6⟩ := vE_spec hE
  obtain ⟨e, he⟩ : E.Nonempty := card_pos.1 hE.pos
  have hpe := (hmem e).1 he
  -- v^E is proportional to p
  have hprop : ∀ x, vE E G x = vE E G e / p e * p x := by
    intro x
    have := ker_zero' hG (even_erase hE he) (hpf _ (even_erase hE he))
      (z := fun x => vE E G x - vE E G e / p e * p x) (fun y hy => ?_) (fun y hy => ?_) x
    · linarith
    · by_cases hye : y = e
      · subst hye; field_simp; ring
      · have hyE : y ∉ E := fun h => hy (mem_erase.2 ⟨hye, h⟩)
        rw [h4 G y hyE, (supp_out hp hp hyE).1]; ring
    · have hyE := mem_of_mem_erase hy
      have e1 : ∑ x, (vE E G x - vE E G e / p e * p x) * G x y =
          ∑ x, vE E G x * G x y - vE E G e / p e * ∑ x, p x * G x y := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
      rw [e1, h6 G hG y hyE, (supp_ker hG hp hp hyE).1]; ring
  obtain ⟨s, hs, h8⟩ := h5 e he
  have hve : vE E G e ≠ 0 := by rw [h8 G hG]; exact sgn_ne hs (hpf _ (even_erase hE he))
  set r := vE E G e / p e
  have hr : r ≠ 0 := div_ne_zero hve hpe.ne'
  have hmar : ∀ y, ∑ x, vE E G x * G x y = r * ∑ x, p x * G x y := fun y => by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [hprop x]; ring
  have hout : ∀ y, y ∉ E → 0 < ∑ x, p x * G x y := fun y hy => by
    refine lt_of_le_of_ne (hp.2.2 y) fun h => ?_
    obtain ⟨t, ht, h9⟩ := h7 y hy
    have h10 := h9 G hG
    rw [hmar, ← h, mul_zero] at h10
    exact sgn_ne ht (hpf _ (even_insert hE hy)) h10.symm
  have key : ∀ c : ℝ, 0 < c * r → GoodS E G c := fun c hc =>
    ⟨fun x hx => by rw [hprop x, ← mul_assoc]; exact mul_pos hc ((hmem x).1 hx),
      fun y hy => by rw [hmar, ← mul_assoc]; exact mul_pos hc (hout y hy)⟩
  rcases lt_or_gt_of_ne hr with h | h
  · exact Or.inr (key _ (by linarith))
  · exact Or.inl (key _ (by linarith))

/-! ### Proposition 8 (d): a wall -/

section Wall

/-- Changing one margin: the margins G with t added for x against y. -/
def bump (G : α → α → ℝ) (x y : α) (t : ℝ) : α → α → ℝ := fun a b =>
  G a b + t * ((if a = x ∧ b = y then 1 else 0) - if a = y ∧ b = x then 1 else 0)

omit [Fintype α] in
lemma skew_bump {G : α → α → ℝ} (hG : Skew G) (x y : α) (t : ℝ) : Skew (bump G x y t) :=
  fun a b => by
    have h1 : (a = x ∧ b = y) ↔ (b = y ∧ a = x) := and_comm
    have h2 : (a = y ∧ b = x) ↔ (b = x ∧ a = y) := and_comm
    simp only [bump, hG a b, h1, h2]; ring

/-- The Pfaffian of S is linear in one margin, with the Pfaffian of the others as
    the coefficient. -/
lemma pfS_bump {G : α → α → ℝ} (hG : Skew G) {S : Finset α} (hS : Even S.card) {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t,
      pfS (bump G x y t) S = pfS G S + t * (s * pfS G ((S.erase y).erase x)) := by
  obtain ⟨-, h1, h2, h3, -⟩ := vE_spec (odd_erase hS hy)
  obtain ⟨s, hs, h4⟩ := h3 y (notMem_erase y S)
  obtain ⟨r, hr, h5⟩ := h2 x (mem_erase.2 ⟨hxy, hx⟩)
  rw [insert_erase hy] at h4
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨s * r, by rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> simp, fun t => ?_⟩
  -- the coordinates of v do not depend on the margins of y
  have hv : ∀ a, vE (S.erase y) (bump G x y t) a = vE (S.erase y) G a := fun a => by
    by_cases ha : a ∈ S.erase y
    · obtain ⟨u, -, h6⟩ := h2 a ha
      rw [h6 _ (skew_bump hG x y t), h6 _ hG]
      congr 1
      refine pfS_congr fun b hb c hc => ?_
      have hb' : b ≠ y := (mem_erase.1 (mem_of_mem_erase hb)).1
      have hc' : c ≠ y := (mem_erase.1 (mem_of_mem_erase hc)).1
      simp [bump, hb', hc']
    · rw [h1 _ a ha, h1 _ a ha]
  have e1 := h4 _ (skew_bump hG x y t)
  have e2 := h4 _ hG
  have e3 : ∑ a, vE (S.erase y) (bump G x y t) a * bump G x y t a y =
      ∑ a, vE (S.erase y) G a * G a y + t * vE (S.erase y) G x := by
    have : ∀ a, vE (S.erase y) (bump G x y t) a * bump G x y t a y =
        vE (S.erase y) G a * G a y + if a = x then t * vE (S.erase y) G x else 0 := fun a => by
      rw [hv a]
      by_cases ha : a = x
      · subst ha; simp [bump, hxy]; ring
      · have : ¬ (a = y ∧ y = x) := fun h => hxy h.2.symm
        simp [bump, ha, this]
    rw [sum_congr rfl fun a _ => this a, sum_add_distrib]
    simp
  rw [e1, e2, h5 G hG] at e3
  have e4 : s * (s * pfS (bump G x y t) S) =
      s * (s * pfS G S + t * (r * pfS G ((S.erase y).erase x))) := by rw [e3]
  linear_combination e4 + (pfS G S - pfS (bump G x y t) S) * hss

variable {G₀ : α → α → ℝ} {S : Finset α}

/-- The Pfaffians of even sets other than S have the signs of G₀. -/
def Near (G₀ : α → α → ℝ) (S : Finset α) (G : α → α → ℝ) : Prop :=
  ∀ T : Finset α, Even T.card → T ≠ S → 0 < pfS G₀ T * pfS G T

lemma ev_near (hne : ∀ T : Finset α, Even T.card → T ≠ S → pfS G₀ T ≠ 0) :
    ∀ᶠ G in 𝓝 G₀, Near G₀ S G := by
  refine eventually_all.2 fun T => ?_
  by_cases hT : Even T.card ∧ T ≠ S
  · have h1 : Continuous fun G : α → α → ℝ => pfS G₀ T * pfS G T := continuous_const.mul (pfS_cont T)
    have h2 : 0 < pfS G₀ T * pfS G₀ T := mul_self_pos.2 (hne T hT.1 hT.2)
    exact ((h1.tendsto G₀).eventually (lt_mem_nhds h2)).mono fun _ h _ _ => h
  · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hT

/-- Both signs of the Pfaffian of S occur near G₀. -/
lemma exists_side (hG₀ : Skew G₀) (hS : Even S.card) (hS0 : pfS G₀ S = 0)
    (hne : ∀ T : Finset α, Even T.card → T ≠ S → pfS G₀ T ≠ 0) {d : ℝ} (hd : d ≠ 0) :
    ∃ G, Skew G ∧ Near G₀ S G ∧ 0 < d * pfS G S := by
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, pfS_empty] at hS0
    exact one_ne_zero hS0
  obtain ⟨y, hy⟩ := hSne
  obtain ⟨x, hx⟩ : (S.erase y).Nonempty := card_pos.1 (odd_erase hS hy).pos
  have hxy := (mem_erase.1 hx).1
  obtain ⟨s, hs, h⟩ := pfS_bump hG₀ hS (mem_of_mem_erase hx) hy hxy
  have hc : s * pfS G₀ ((S.erase y).erase x) ≠ 0 := by
    refine sgn_ne hs (hne _ (even_erase (odd_erase hS hy) hx) fun h => ?_)
    exact notMem_erase y S (mem_of_mem_erase (h ▸ hy))
  set c := s * pfS G₀ ((S.erase y).erase x)
  have hcont : Tendsto (fun t : ℝ => bump G₀ x y (t * (d * c))) (𝓝[>] 0) (𝓝 G₀) := by
    have h1 : Continuous fun t : ℝ => bump G₀ x y (t * (d * c)) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      unfold bump; fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h3 : bump G₀ x y (0 * (d * c)) = G₀ := by funext a b; simp [bump]
    rwa [h3] at h2
  obtain ⟨t, ht, ht0⟩ := ((hcont.eventually (ev_near hne)).and self_mem_nhdsWithin).exists
  refine ⟨_, skew_bump hG₀ x y _, ht, ?_⟩
  rw [h, hS0, zero_add]
  have : d * (t * (d * c) * c) = t * (d * c) ^ 2 := by ring
  rw [this]
  exact mul_pos ht0 (by positivity)

/-- The signs of all even Pfaffians decide the conditions of Proposition 8 (b). -/
lemma good_transfer {E : Finset α} (hE : Odd E.card) {G G' : α → α → ℝ} (hG : Skew G)
    (hG' : Skew G') {c : ℝ} (h1 : ∀ x ∈ E, 0 < pfS G (E.erase x) * pfS G' (E.erase x))
    (h2 : ∀ y, y ∉ E → 0 < pfS G (insert y E) * pfS G' (insert y E)) (h : GoodS E G c) :
    GoodS E G' c := by
  obtain ⟨-, -, h5, h6, -⟩ := vE_spec hE
  have key : ∀ s a b : ℝ, (s = 1 ∨ s = -1) → 0 < a * b → 0 < c * (s * a) → 0 < c * (s * b) := by
    intro s a b hs hab hca
    have : 0 < (c * (s * a)) * (c * (s * b)) := by
      have hc : c ≠ 0 := fun h => by rw [h, zero_mul] at hca; exact lt_irrefl _ hca
      have e : (c * (s * a)) * (c * (s * b)) = c ^ 2 * (s * s) * (a * b) := by ring
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [e, hss]; positivity
    exact (mul_pos_iff_of_pos_left hca).1 this
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨s, hs, h7⟩ := h5 x hx
    have := h.1 x hx
    rw [h7 _ hG] at this
    rw [h7 _ hG']
    exact key _ _ _ hs (h1 x hx) this
  · obtain ⟨s, hs, h7⟩ := h6 y hy
    have := h.2 y hy
    rw [h7 _ hG] at this
    rw [h7 _ hG']
    exact key _ _ _ hs (h2 y hy) this

/-- Two points near the wall on the same side have the same sets. -/
lemma same_side {E : Finset α} (hE : Odd E.card) {G G' : α → α → ℝ} (hG : Skew G) (hG' : Skew G')
    (hn : Near G₀ S G) (hn' : Near G₀ S G') (hs : 0 < pfS G S * pfS G' S) {c : ℝ}
    (h : GoodS E G c) : GoodS E G' c := by
  have hT : ∀ T : Finset α, Even T.card → 0 < pfS G T * pfS G' T := fun T hT => by
    by_cases h : T = S
    · rw [h]; exact hs
    · have h1 := mul_pos (hn T hT h) (hn' T hT h)
      have e : pfS G₀ T * pfS G T * (pfS G₀ T * pfS G' T) = pfS G₀ T ^ 2 * (pfS G T * pfS G' T) := by
        ring
      rw [e] at h1
      exact pos_of_mul_pos_of_nonneg_left' h1 (sq_nonneg _)
  exact good_transfer hE hG hG' (fun x hx => hT _ (even_erase hE hx))
    (fun y hy => hT _ (even_insert hE hy)) h
where
  pos_of_mul_pos_of_nonneg_left' {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
    by_contra hb
    exact absurd (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.1 hb)) (not_le.2 h)

/-- What a set that carries the lottery on one side has at the wall. -/
structure Side (G₀ : α → α → ℝ) (S E : Finset α) (d : ℝ) : Prop where
  odd : Odd E.card
  /-- E is S without one candidate or S with one more. -/
  shape : (∃ z ∈ S, E = S.erase z) ∨ ∃ y, y ∉ S ∧ E = insert y S
  max : IsMaxL G₀ (pE E G₀)
  cont : Tendsto (pE E) (𝓝 G₀) (𝓝 (pE E G₀))
  /-- Near the wall, on the side d, p^E is the unique maximal lottery. -/
  near : ∀ᶠ G in 𝓝 G₀, Skew G → 0 < d * pfS G S → ∀ σ, IsMaxL G σ ↔ σ = pE E G

/-- **One side of the wall.** -/
theorem exists_side_set [Nonempty α] (hG₀ : Skew G₀) (hS : Even S.card) (hS0 : pfS G₀ S = 0)
    (hne : ∀ T : Finset α, Even T.card → T ≠ S → pfS G₀ T ≠ 0)
    (hnu : ∃ p q, IsMaxL G₀ p ∧ IsMaxL G₀ q ∧ p ≠ q) {d : ℝ} (hd : d ≠ 0) :
    ∃ (E : Finset α) (c : ℝ) (G : α → α → ℝ), Side G₀ S E d ∧ (c = 1 ∨ c = -1) ∧ Skew G ∧
      Near G₀ S G ∧ 0 < d * pfS G S ∧ GoodS E G c := by
  obtain ⟨G, hG, hn, hside⟩ := exists_side hG₀ hS hS0 hne hd
  have hpf : ∀ T : Finset α, Even T.card → pfS G T ≠ 0 := fun T hT h => by
    by_cases hTS : T = S
    · rw [← hTS, h, mul_zero] at hside; exact lt_irrefl _ hside
    · have := hn T hT hTS
      rw [h, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨E, hE, hgood⟩ := exists_good hG hpf
  obtain ⟨c, hc, hgc⟩ := hgood.sign
  -- E involves S, since otherwise its conditions hold at the wall
  have hshape : (∃ z ∈ S, E = S.erase z) ∨ ∃ y, y ∉ S ∧ E = insert y S := by
    by_contra hno
    simp only [not_or, not_exists, not_and] at hno
    have hg0 : GoodS E G₀ c := good_transfer hE hG hG₀
      (fun x hx => by
        have : E.erase x ≠ S := fun h => hno.2 x (h ▸ notMem_erase x E) (by rw [← h, insert_erase hx])
        rw [mul_comm]; exact hn _ (even_erase hE hx) this)
      (fun y hy => by
        have : insert y E ≠ S := fun h => hno.1 y (h ▸ mem_insert_self y E)
          (by rw [← h, erase_insert hy])
        rw [mul_comm]; exact hn _ (even_insert hE hy) this) hgc
    obtain ⟨p, q, hp, hq, hpq⟩ := hnu
    have h8 := prop8b hE hG₀ (good_of hc hg0)
    exact hpq (((h8 p).1 hp).trans ((h8 q).1 hq).symm)
  obtain ⟨hcont, -, h5, h6, -⟩ := vE_spec hE
  have key : ∀ (s a b : ℝ), (s = 1 ∨ s = -1) → 0 < b * a → 0 < c * (s * a) → 0 < c * (s * b) := by
    intro s a b hs hab hca
    rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> simp only [one_mul, neg_mul, neg_neg] at hca ⊢ <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with h | h <;> linarith [h.1, h.2]
  -- weak signs at the wall
  have w1 : ∀ x ∈ E, E.erase x ≠ S → 0 < c * vE E G₀ x := fun x hx h => by
    obtain ⟨s, hs, h7⟩ := h5 x hx
    have := hgc.1 x hx
    rw [h7 _ hG] at this
    rw [h7 _ hG₀]
    exact key _ _ _ hs (hn _ (even_erase hE hx) h) this
  have w2 : ∀ x ∈ E, 0 ≤ c * vE E G₀ x := fun x hx => by
    by_cases h : E.erase x = S
    · obtain ⟨s, -, h7⟩ := h5 x hx
      rw [h7 _ hG₀, h, hS0]; simp
    · exact (w1 x hx h).le
  have w3 : ∀ y, y ∉ E → 0 ≤ c * ∑ x, vE E G₀ x * G₀ x y := fun y hy => by
    obtain ⟨s, hs, h7⟩ := h6 y hy
    rw [h7 _ hG₀]
    by_cases h : insert y E = S
    · rw [h, hS0]; simp
    · have := hgc.2 y hy
      rw [h7 _ hG] at this
      exact (key _ _ _ hs (hn _ (even_insert hE hy) h) this).le
  have w4 : ∃ x ∈ E, 0 < c * vE E G₀ x := by
    obtain ⟨x, hx⟩ : E.Nonempty := card_pos.1 hE.pos
    by_cases h : E.erase x = S
    · have hSne : S.Nonempty := by
        by_contra h'
        rw [not_nonempty_iff_eq_empty] at h'
        rw [h', pfS_empty] at hS0
        exact one_ne_zero hS0
      obtain ⟨z, hz⟩ := hSne
      have hzE : z ∈ E := mem_of_mem_erase (h ▸ hz)
      exact ⟨z, hzE, w1 z hzE fun h' => notMem_erase z E (h' ▸ hz)⟩
    · exact ⟨x, hx, w1 x hx h⟩
  obtain ⟨hmax, hsum⟩ := pE_max hE hG₀ w2 w4 w3
  have hsum0 : ∑ x, vE E G₀ x ≠ 0 := fun h => by rw [h, mul_zero] at hsum; exact lt_irrefl _ hsum
  refine ⟨E, c, G, ⟨hE, hshape, hmax, ?_, ?_⟩, hc, hG, hn, hside, hgc⟩
  · refine tendsto_pi_nhds.2 fun x => ?_
    exact ((hcont x).tendsto G₀).div
      ((continuous_finsetSum _ fun y _ => hcont y).tendsto G₀) hsum0
  · filter_upwards [ev_near hne] with G' hn' hG' hside'
    refine prop8b hE hG' (good_of hc (same_side hE hG hG' hn hn' ?_ hgc))
    have h1 := mul_pos hside hside'
    have e : d * pfS G S * (d * pfS G' S) = d ^ 2 * (pfS G S * pfS G' S) := by ring
    rw [e] at h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1

/-- At the wall every maximal lottery lives on S and lies in the kernel of its
    margins, and two different ones use all of S. -/
lemma supp_eq (hG₀ : Skew G₀) (hS0 : pfS G₀ S = 0)
    (hne : ∀ T : Finset α, Even T.card → T ≠ S → pfS G₀ T ≠ 0) {p q : α → ℝ}
    (hp : IsMaxL G₀ p) (hq : IsMaxL G₀ q) (hpq : p ≠ q) : supp p q = S := by
  rcases Nat.even_or_odd (supp p q).card with h | h
  · by_contra h'
    exact hne _ h h' (pf_even hG₀ hp hq h)
  · exfalso
    have key : ∀ e ∈ supp p q, (supp p q).erase e = S := fun e he => by
      by_contra h'
      exact hne _ (even_erase h he) h' (pf_comb hG₀ hp hq hpq h he)
    obtain ⟨e, he, -⟩ := exists_supp (q := q) hp
    have h1 := key e he
    have hSne : S.Nonempty := by
      by_contra h'
      rw [not_nonempty_iff_eq_empty] at h'
      rw [h', pfS_empty] at hS0
      exact one_ne_zero hS0
    obtain ⟨z, hz⟩ := hSne
    have hz' : z ∈ supp p q := mem_of_mem_erase (h1 ▸ hz)
    exact notMem_erase z _ ((key z hz').symm ▸ hz)

/-- **Proposition 8 (d).** Let the Pfaffian of exactly one even set S vanish at G₀,
    and let the maximal lottery there not be unique. Then there are two different
    odd sets E₁ and E₂, each S without one candidate or S with one more, such that
    the maximal lotteries at G₀ form the segment between p^{E₁} and p^{E₂}, which
    are different; and near G₀ the maximal lottery is unique, p^{E₁} where the
    Pfaffian of S is positive and p^{E₂} where it is negative, and tends to the
    corresponding endpoint. -/
theorem prop8d [Nonempty α] (hG₀ : Skew G₀) (hS : Even S.card) (hS0 : pfS G₀ S = 0)
    (hne : ∀ T : Finset α, Even T.card → T ≠ S → pfS G₀ T ≠ 0)
    (hnu : ∃ p q, IsMaxL G₀ p ∧ IsMaxL G₀ q ∧ p ≠ q) :
    ∃ E₁ E₂ : Finset α, Side G₀ S E₁ 1 ∧ Side G₀ S E₂ (-1) ∧ E₁ ≠ E₂ ∧ pE E₁ G₀ ≠ pE E₂ G₀ ∧
      {p | IsMaxL G₀ p} = segment ℝ (pE E₁ G₀) (pE E₂ G₀) := by
  obtain ⟨E₁, c₁, G₁, s₁, hc₁, hG₁, hn₁, hd₁, hg₁⟩ :=
    exists_side_set hG₀ hS hS0 hne hnu one_ne_zero
  obtain ⟨E₂, c₂, G₂, s₂, hc₂, hG₂, hn₂, hd₂, hg₂⟩ :=
    exists_side_set hG₀ hS hS0 hne hnu (neg_ne_zero.2 one_ne_zero)
  -- another maximal lottery
  have hother : ∀ r, IsMaxL G₀ r → ∃ r', IsMaxL G₀ r' ∧ r ≠ r' := fun r _ => by
    obtain ⟨p, q, hp, hq, hpq⟩ := hnu
    by_cases h : r = p
    · exact ⟨q, hq, h ▸ hpq⟩
    · exact ⟨p, hp, h⟩
  have hout : ∀ r, IsMaxL G₀ r → ∀ x, x ∉ S → r x = 0 := fun r hr x hx => by
    obtain ⟨r', hr', h⟩ := hother r hr
    rw [← supp_eq hG₀ hS0 hne hr hr' h] at hx
    exact (supp_out hr hr' hx).1
  have hker : ∀ r, IsMaxL G₀ r → ∀ x ∈ S, ∑ a, r a * G₀ a x = 0 := fun r hr x hx => by
    obtain ⟨r', hr', h⟩ := hother r hr
    rw [← supp_eq hG₀ hS0 hne hr hr' h] at hx
    exact (supp_ker hG₀ hr hr' hx).1
  -- the condition that ends the segment at the lottery of a side
  have hφ : ∀ {E d}, Side G₀ S E d → ∃ φ : (α → ℝ) →ₗ[ℝ] ℝ, (∀ r, IsMaxL G₀ r → 0 ≤ φ r) ∧
      φ (pE E G₀) = 0 ∧ ∀ r, IsMaxL G₀ r → φ r = 0 → r = pE E G₀ := by
    intro E d hs
    obtain ⟨-, h1, -, -, h2⟩ := vE_spec hs.odd
    have hkE : ∀ y ∈ E, ∑ x, pE E G₀ x * G₀ x y = 0 := fun y hy => by
      have : ∑ x, pE E G₀ x * G₀ x y = (∑ x, vE E G₀ x * G₀ x y) / ∑ x, vE E G₀ x := by
        rw [sum_div]; exact sum_congr rfl fun x _ => by rw [pE]; ring
      rw [this, h2 G₀ hG₀ y hy, zero_div]
    rcases hs.shape with ⟨z, hz, rfl⟩ | ⟨y, hy, rfl⟩
    · have h0 : pE (S.erase z) G₀ z = 0 := by rw [pE, h1 _ z (notMem_erase z S), zero_div]
      refine ⟨LinearMap.proj z, fun r hr => hr.1 z, h0, fun r hr hr0 => ?_⟩
      by_contra h
      have hz' := hz
      rw [← supp_eq hG₀ hS0 hne hr hs.max h] at hz'
      rcases (mem_filter.1 hz').2 with h3 | h3
      · exact h3.ne' hr0
      · exact h3.ne' h0
    · let φ : (α → ℝ) →ₗ[ℝ] ℝ := ∑ x, G₀ x y • LinearMap.proj x
      have hφr : ∀ r, φ r = ∑ x, r x * G₀ x y := fun r => by
        simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        exact sum_congr rfl fun x _ => mul_comm _ _
      refine ⟨φ, fun r hr => by rw [hφr]; exact hr.2.2 y, by rw [hφr]; exact hkE y (mem_insert_self y S),
        fun r hr hr0 => ?_⟩
      by_contra h
      rw [hφr] at hr0
      obtain ⟨e, he, -⟩ := exists_supp (q := pE (insert y S) G₀) hr
      obtain ⟨⟨x, hx⟩, h0⟩ := exists_comb hr hs.max h he
      have heS : e ∈ S := supp_eq hG₀ hS0 hne hr hs.max h ▸ he
      have hT : insert y (S.erase e) ≠ S := fun h' => hy (h' ▸ mem_insert_self y _)
      have hTe : Even (insert y (S.erase e)).card :=
        even_insert (odd_erase hS heS) fun h' => hy (mem_of_mem_erase h')
      refine hx (ker_zero' hG₀ hTe (hne _ hTe hT)
        (z := fun x => pE (insert y S) G₀ e * r x - r e * pE (insert y S) G₀ x)
        (fun a ha => ?_) (fun a ha => ?_) x)
      · by_cases hae : a = e
        · subst hae; exact h0
        · have haS : a ∉ S := fun h' => ha (mem_insert_of_mem (mem_erase.2 ⟨hae, h'⟩))
          rw [hout r hr a haS, hout _ hs.max a haS]; ring
      · have e1 : ∑ x, (pE (insert y S) G₀ e * r x - r e * pE (insert y S) G₀ x) * G₀ x a =
            pE (insert y S) G₀ e * ∑ x, r x * G₀ x a - r e * ∑ x, pE (insert y S) G₀ x * G₀ x a := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by ring
        rw [e1]
        rcases mem_insert.1 ha with rfl | ha
        · rw [hr0, hkE _ (mem_insert_self _ S)]; ring
        · rw [hker r hr a (mem_of_mem_erase ha), hker _ hs.max a (mem_of_mem_erase ha)]; ring
  -- the two sets differ: the sign of the Pfaffian of S enters the conditions of each
  have hE : E₁ ≠ E₂ := by
    rintro rfl
    obtain ⟨-, -, h5, h6, -⟩ := vE_spec s₁.odd
    have hflip : pfS G₁ S * pfS G₂ S < 0 := by nlinarith
    have hrest : ∀ T : Finset α, Even T.card → T ≠ S → 0 < pfS G₁ T * pfS G₂ T := fun T hT h => by
      have h1 := mul_pos (hn₁ T hT h) (hn₂ T hT h)
      have e : pfS G₀ T * pfS G₁ T * (pfS G₀ T * pfS G₂ T) = pfS G₀ T ^ 2 * (pfS G₁ T * pfS G₂ T) := by
        ring
      rw [e] at h1
      exact (mul_pos_iff_of_pos_left (by
        have := hne T hT h
        positivity)).1 h1
    -- the product of the two common signs, read at a set T
    have prod : ∀ s a b : ℝ, (s = 1 ∨ s = -1) → 0 < c₁ * (s * a) → 0 < c₂ * (s * b) →
        0 < c₁ * c₂ * (a * b) := fun s a b hs h1 h2 => by
      have h3 := mul_pos h1 h2
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have e : c₁ * (s * a) * (c₂ * (s * b)) = s * s * (c₁ * c₂ * (a * b)) := by ring
      rwa [e, hss, one_mul] at h3
    have atE : ∀ x ∈ E₁, 0 < c₁ * c₂ * (pfS G₁ (E₁.erase x) * pfS G₂ (E₁.erase x)) := fun x hx => by
      obtain ⟨s, hs, h7⟩ := h5 x hx
      have a1 := hg₁.1 x hx
      have a2 := hg₂.1 x hx
      rw [h7 _ hG₁] at a1
      rw [h7 _ hG₂] at a2
      exact prod s _ _ hs a1 a2
    have outE : ∀ y, y ∉ E₁ → 0 < c₁ * c₂ * (pfS G₁ (insert y E₁) * pfS G₂ (insert y E₁)) :=
      fun y hy => by
        obtain ⟨s, hs, h7⟩ := h6 y hy
        have a1 := hg₁.2 y hy
        have a2 := hg₂.2 y hy
        rw [h7 _ hG₁] at a1
        rw [h7 _ hG₂] at a2
        exact prod s _ _ hs a1 a2
    have hcontra : ∀ T : Finset α, Even T.card → T ≠ S →
        0 < c₁ * c₂ * (pfS G₁ T * pfS G₂ T) → 0 < c₁ * c₂ * (pfS G₁ S * pfS G₂ S) → False :=
      fun T hT h h1 h2 => by
        have h3 := (pos_iff_pos_of_mul_pos h1).2 (hrest T hT h)
        nlinarith
    rcases s₁.shape with ⟨z, hz, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨x, hx⟩ : (S.erase z).Nonempty := card_pos.1 s₁.odd.pos
      refine hcontra _ (even_erase s₁.odd hx) (fun h => ?_) (atE x hx) ?_
      · exact notMem_erase z S (mem_of_mem_erase (h ▸ hz))
      · have := outE z (notMem_erase z S)
        rwa [insert_erase hz] at this
    · have hSne : S.Nonempty := by
        by_contra h'
        rw [not_nonempty_iff_eq_empty] at h'
        rw [h', pfS_empty] at hS0
        exact one_ne_zero hS0
      obtain ⟨x, hx⟩ := hSne
      refine hcontra _ (even_erase s₁.odd (mem_insert_of_mem hx)) (fun h => ?_)
        (atE x (mem_insert_of_mem hx)) ?_
      · exact notMem_erase x (insert y S) (by rw [h]; exact hx)
      · have := atE y (mem_insert_self y S)
        rwa [erase_insert hy] at this
  -- so do the two lotteries
  have hp : pE E₁ G₀ ≠ pE E₂ G₀ := by
    intro h
    have hk : ∀ {E d}, Side G₀ S E d → (∀ x, x ∉ E → pE E G₀ x = 0) ∧
        ∀ y ∈ E, ∑ x, pE E G₀ x * G₀ x y = 0 := fun {E d} hs => by
      obtain ⟨-, h1, -, -, h2⟩ := vE_spec hs.odd
      refine ⟨fun x hx => by rw [pE, h1 _ x hx, zero_div], fun y hy => ?_⟩
      have : ∑ x, pE E G₀ x * G₀ x y = (∑ x, vE E G₀ x * G₀ x y) / ∑ x, vE E G₀ x := by
        rw [sum_div]; exact sum_congr rfl fun x _ => by rw [pE]; ring
      rw [this, h2 G₀ hG₀ y hy, zero_div]
    obtain ⟨a1, b1⟩ := hk s₁
    obtain ⟨a2, b2⟩ := hk s₂
    rw [← h] at a2 b2
    have hm := s₁.max
    -- no nonzero vector on an even set other than S lies in the kernel
    have hno : ∀ T : Finset α, Even T.card → T ≠ S → (∀ x, x ∉ T → pE E₁ G₀ x = 0) →
        (∀ y ∈ T, ∑ x, pE E₁ G₀ x * G₀ x y = 0) → False := fun T hT hTS h1 h2 => by
      have h3 := ker_zero' hG₀ hT (hne T hT hTS) h1 h2
      have h4 := hm.2.1
      rw [sum_eq_zero fun x _ => h3 x] at h4
      exact zero_ne_one h4
    rcases s₁.shape with ⟨z, hz, e1⟩ | ⟨y, hy, e1⟩ <;> rcases s₂.shape with ⟨z', hz', e2⟩ | ⟨y', hy', e2⟩
    · have hzz : z' ≠ z := fun h' => hE (by rw [e1, e2, h'])
      refine hno ((S.erase z).erase z') (even_erase (odd_erase hS hz) (mem_erase.2 ⟨hzz, hz'⟩))
        (fun h' => notMem_erase z S (mem_of_mem_erase (h' ▸ hz))) (fun x hx => ?_) fun y hy => ?_
      · by_cases hx1 : x ∈ E₁
        · refine a2 x fun hx2 => hx ?_
          rw [e1] at hx1; rw [e2] at hx2
          exact mem_erase.2 ⟨(mem_erase.1 hx2).1, hx1⟩
        · exact a1 x hx1
      · exact b1 y (e1 ▸ mem_of_mem_erase hy)
    · have hyz : y' ∉ S.erase z := fun h' => hy' (mem_of_mem_erase h')
      refine hno (insert y' (S.erase z)) (even_insert (odd_erase hS hz) hyz)
        (fun h' => hy' (h' ▸ mem_insert_self y' _)) (fun x hx => ?_) fun y hy => ?_
      · exact a1 x fun h' => hx (mem_insert_of_mem (e1 ▸ h'))
      · refine b2 y (e2 ▸ ?_)
        rcases mem_insert.1 hy with rfl | hy
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_of_mem_erase hy)
    · have hyz : y ∉ S.erase z' := fun h' => hy (mem_of_mem_erase h')
      refine hno (insert y (S.erase z')) (even_insert (odd_erase hS hz') hyz)
        (fun h' => hy (h' ▸ mem_insert_self y _)) (fun x hx => ?_) fun a ha => ?_
      · exact a2 x fun h' => hx (mem_insert_of_mem (e2 ▸ h'))
      · refine b1 a (e1 ▸ ?_)
        rcases mem_insert.1 ha with rfl | ha
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_of_mem_erase ha)
    · have hyy : y' ≠ y := fun h' => hE (by rw [e1, e2, h'])
      have hy'E : y' ∉ insert y S := fun h' => (mem_insert.1 h').elim hyy hy'
      have hodd : Odd (insert y S).card := by rw [← e1]; exact s₁.odd
      refine hno (insert y' (insert y S)) (even_insert hodd hy'E)
        (fun h' => hy' (h' ▸ mem_insert_self y' _)) (fun x hx => ?_) fun a ha => ?_
      · exact hout _ hm x fun h' => hx (mem_insert_of_mem (mem_insert_of_mem h'))
      · rcases mem_insert.1 ha with rfl | ha
        · exact b2 _ (e2 ▸ mem_insert_self _ _)
        · exact b1 a (e1 ▸ ha)
  refine ⟨E₁, E₂, s₁, s₂, hE, hp, Set.Subset.antisymm (fun r hr => ?_) ?_⟩
  swap
  · exact (convex_max' G₀).segment_subset s₁.max s₂.max
  -- r lies on the line through the two lotteries
  set p₁ := pE E₁ G₀
  set p₂ := pE E₂ G₀
  obtain ⟨e, he⟩ : ∃ e, p₂ e - p₁ e ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hp (funext fun x => by linarith [h' x])
  have heS : e ∈ S := by
    by_contra h'
    exact he (by simp only [p₁, p₂, hout _ s₁.max e h', hout _ s₂.max e h', sub_zero])
  let t := (r e - p₁ e) / (p₂ e - p₁ e)
  let w : α → ℝ := fun x => r x - p₁ x - t * (p₂ x - p₁ x)
  let u : α → ℝ := fun x => (p₂ e - p₁ e) * p₁ x - p₁ e * (p₂ x - p₁ x)
  have hwe : w e = 0 := by simp only [w, t]; field_simp; ring
  have hue : u e = 0 := by simp only [u]; ring
  have hwS : ∑ x, w x = 0 := by
    simp only [w, sum_sub_distrib, ← mul_sum, hr.2.1, s₁.max.2.1, s₂.max.2.1, p₁, p₂]; ring
  have huS : ∑ x, u x = p₂ e - p₁ e := by
    simp only [u, sum_sub_distrib, ← mul_sum, s₁.max.2.1, s₂.max.2.1, p₁, p₂]; ring
  have hwz : ∀ x, w x = 0 := by
    by_contra hw
    push Not at hw
    obtain ⟨f, hf⟩ := hw
    have hfe : f ≠ e := fun h' => hf (h' ▸ hwe)
    have hfS : f ∈ S := by
      by_contra h'
      exact hf (by simp only [w, hout _ hr f h', hout _ s₁.max f h', hout _ s₂.max f h', p₁, p₂]; ring)
    have hfE : f ∈ S.erase e := mem_erase.2 ⟨hfe, hfS⟩
    have hT := even_erase (odd_erase hS heS) hfE
    have h0 := ker_zero' hG₀ hT (hne _ hT fun h' => notMem_erase e S (mem_of_mem_erase (h' ▸ heS)))
      (z := fun x => w f * u x - u f * w x) (fun x hx => ?_) fun y hy => ?_
    · have h1 : w f * ∑ x, u x - u f * ∑ x, w x = 0 := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_eq_zero fun x _ => h0 x
      rw [hwS, huS, mul_zero, sub_zero] at h1
      exact (mul_ne_zero hf he) h1
    · by_cases hxf : x = f
      · subst hxf; ring
      by_cases hxe : x = e
      · subst hxe; rw [hwe, hue]; ring
      have hxS : x ∉ S := fun h' => hx (mem_erase.2 ⟨hxf, mem_erase.2 ⟨hxe, h'⟩⟩)
      simp only [w, u, hout _ hr x hxS, hout _ s₁.max x hxS, hout _ s₂.max x hxS, p₁, p₂]; ring
    · have hyS := mem_of_mem_erase (mem_of_mem_erase hy)
      have k0 := hker _ hr y hyS
      have k1 := hker _ s₁.max y hyS
      have k2 := hker _ s₂.max y hyS
      have e1 : ∑ x, (w f * u x - u f * w x) * G₀ x y =
          (w f * (p₂ e - p₁ e) + w f * p₁ e + u f - u f * t) * ∑ x, p₁ x * G₀ x y +
          (u f * t - w f * p₁ e) * ∑ x, p₂ x * G₀ x y - u f * ∑ x, r x * G₀ x y := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, w, u]
        exact sum_congr rfl fun x _ => by ring
      rw [e1, k0, k1, k2]; ring
  have hrt : r = (1 - t) • p₁ + t • p₂ := by
    funext x
    have := hwz x
    simp only [w] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  -- and between them
  obtain ⟨φ₁, f1, f2, f3⟩ := hφ s₁
  obtain ⟨φ₂, g1, g2, g3⟩ := hφ s₂
  have ht0 : 0 ≤ t := by
    have h1 := f1 r hr
    rw [hrt, map_add, map_smul, map_smul, f2, smul_zero, zero_add, smul_eq_mul] at h1
    have h2 : 0 < φ₁ p₂ := lt_of_le_of_ne (f1 _ s₂.max) fun h => hp (f3 _ s₂.max h.symm).symm
    exact nonneg_of_mul_nonneg_left h1 h2
  have ht1 : 0 ≤ 1 - t := by
    have h1 := g1 r hr
    rw [hrt, map_add, map_smul, map_smul, g2, smul_zero, add_zero, smul_eq_mul] at h1
    have h2 : 0 < φ₂ p₁ := lt_of_le_of_ne (g1 _ s₁.max) fun h => hp (g3 _ s₁.max h.symm)
    exact nonneg_of_mul_nonneg_left h1 h2
  exact ⟨1 - t, t, ht1, ht0, by ring, hrt.symm⟩
where
  convex_max' (G : α → α → ℝ) : Convex ℝ {p | IsMaxL G p} := by
    intro p hp q hq a c ha hc hac
    refine ⟨fun x => ?_, ?_, fun y => ?_⟩
    · exact add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hc (hq.1 x))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2.1,
        hq.2.1, mul_one, hac]
    · have e : ∑ x, (a • p + c • q) x * G x y = a * ∑ x, p x * G x y + c * ∑ x, q x * G x y := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact add_nonneg (mul_nonneg ha (hp.2.2 y)) (mul_nonneg hc (hq.2.2 y))

end Wall

end PfaffianLotteries
