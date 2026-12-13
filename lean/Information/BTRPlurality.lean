/-
  *Instant Runoff and BTR-Plurality under a Common Rationale*
  (`notes/strategy/strategic-information/irv-btr_plurality.md`), Propositions 1 and 2,
  in the corner, with three candidates.

  Setting as in `IRVPlurality.lean`, whose sincere ranking `srank`, counts `N`,
  `cnt`, `nf` and the encoding of ballots are reused. A poll names the order
  T > M > B by first preferences, the expected winner S of the first runoff
  between M and B (the other is o), the expected winner L of S against T, and
  W, the winner of o against T. The value of a ballot at F is `dF` (half the
  difference of S and T, in the order the ballot ranks them), at E′ it is `dE`
  (half of u_L − u_W if the ballot ranks S above o, of u_W − u_L otherwise);
  ties go to the sincere ranking. `Best` is the lexicographic maximum; one
  exists (`exists_best`).

  * Proposition 1. `best_reply`: a best reply ranks S and T sincerely, ranks S
    above o exactly when the voter prefers L to W (if L ≠ W), and ranks o and T
    sincerely; if L = W it is the sincere ranking. The note's statement leaves
    out the proviso L ≠ W, which its proof uses. The proof goes through the
    voter's ranking: `best_ord` reduces a best reply to a condition on rankings,
    and `ord_best` checks the six rankings of the voter against the six ballots
    for every poll (by `decide`).
  * Proposition 2. `condorcet`: the winner L of a self-confirming poll beats
    both other candidates by majority. This is stronger than the note, whose
    proof assumes that a Condorcet winner exists: there is no self-confirming
    poll without one (`no_selfConfirming_of_cycle` is the case L = S, W = T, in
    which S gets the first preference of every voter who prefers S to T).

  Not here: the computed sections (5 and 6).
-/

module

public import Mathlib
public import Information.IRVPlurality

@[expose] public section

open Finset IRVPlurality

namespace BTRPlurality

/-- A poll. -/
structure Poll where
  T : Fin 3
  M : Fin 3
  B : Fin 3
  S : Fin 3
  o : Fin 3
  L : Fin 3
  W : Fin 3
  hTM : T ≠ M
  hTB : T ≠ B
  hMB : M ≠ B
  hSo : (S = M ∧ o = B) ∨ (S = B ∧ o = M)
  hL : L = S ∨ L = T
  hW : W = o ∨ W = T

variable (u : Fin 3 → ℝ) (P : Poll)

/-- The value at F. -/
noncomputable def dF (π : Fin 3 → Fin 3) : ℝ :=
  if π P.S < π P.T then (u P.S - u P.T) / 2 else (u P.T - u P.S) / 2

/-- The value at E′. -/
noncomputable def dE (π : Fin 3 → Fin 3) : ℝ :=
  if π P.S < π P.o then (u P.L - u P.W) / 2 else (u P.W - u P.L) / 2

/-- A best reply in the corner: lexicographically best in (dF, dE, −inv). -/
def Best (π : Fin 3 → Fin 3) : Prop :=
  Function.Injective π ∧ ∀ τ : Fin 3 → Fin 3, Function.Injective τ →
    dF u P τ ≤ dF u P π ∧
      (dF u P τ = dF u P π → dE u P τ ≤ dE u P π ∧ (dE u P τ = dE u P π → inv u π ≤ inv u τ))

/-- A best reply exists. -/
theorem exists_best : ∃ π, Best u P π := by
  classical
  let S : Finset (Fin 3 → Fin 3) := univ.filter Function.Injective
  have hS : S.Nonempty := ⟨id, by simp [S, Function.injective_id]⟩
  obtain ⟨π, hπ, hmax⟩ := S.exists_max_image
    (fun τ => toLex (dF u P τ, toLex (dE u P τ, -(inv u τ : ℤ)))) hS
  refine ⟨π, (mem_filter.1 hπ).2, fun τ hτ => ?_⟩
  have h := hmax τ (by simp [S, hτ])
  simp only [Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h1, h | ⟨h2, h3⟩⟩
  · exact ⟨h.le, fun e => absurd e h.ne⟩
  · exact ⟨h1.le, fun _ => ⟨h.le, fun e => absurd e h.ne⟩⟩
  · exact ⟨h1.le, fun _ => ⟨h2.le, fun _ => by omega⟩⟩

lemma P_TS {P : Poll} : P.T ≠ P.S := by rcases P.hSo with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> [exact P.hTM; exact P.hTB]
lemma P_To {P : Poll} : P.T ≠ P.o := by rcases P.hSo with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> [exact P.hTB; exact P.hTM]
lemma P_So {P : Poll} : P.S ≠ P.o := by
  rcases P.hSo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact P.hMB; exact P.hMB.symm]

/-! ### Rankings -/

/-- The six rankings. -/
def rk : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

lemma rk_inj : ∀ k, Function.Injective (rk k) := by decide

lemma rk_cover' : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∃ i : Fin 6, rk i 0 = a ∧ rk i 1 = b ∧ rk i 2 = c := by decide

lemma rk_cover {π : Fin 3 → Fin 3} (h : Function.Injective π) : ∃ i, π = rk i := by
  obtain ⟨i, h0, h1, h2⟩ := rk_cover' (π 0) (π 1) (π 2) (h.ne (by decide)) (h.ne (by decide))
    (h.ne (by decide))
  exact ⟨i, funext fun x => by fin_cases x <;> simp [h0, h1, h2]⟩

/-- The pairs a ballot ranks against a ranking. -/
abbrev invO (ρ π : Fin 3 → Fin 3) : ℕ := #{q : Fin 3 × Fin 3 | ρ q.1 < ρ q.2 ∧ π q.2 < π q.1}

/-- A best reply in terms of the voter's ranking ρ. -/
abbrev BestR (ρ : Fin 3 → Fin 3) (T S o L W : Fin 3) (π : Fin 3 → Fin 3) : Prop :=
  ∀ k : Fin 6, ((rk k S < rk k T ↔ ρ S < ρ T) → (π S < π T ↔ ρ S < ρ T)) ∧
    (((rk k S < rk k T ↔ ρ S < ρ T) ↔ (π S < π T ↔ ρ S < ρ T)) →
      (L ≠ W → (rk k S < rk k o ↔ ρ L < ρ W) → (π S < π o ↔ ρ L < ρ W)) ∧
      ((L = W ∨ ((rk k S < rk k o ↔ ρ L < ρ W) ↔ (π S < π o ↔ ρ L < ρ W))) →
        invO ρ π ≤ invO ρ (rk k)))

set_option maxRecDepth 10000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- **Proposition 1 on rankings**, checked for every ranking of the voter, every
    ballot and every poll. -/
theorem ord_best : ∀ i j : Fin 6, ∀ L W T S o : Fin 3, T ≠ S → T ≠ o → S ≠ o →
    (L = S ∨ L = T) → (W = o ∨ W = T) → BestR (rk j) T S o L W (rk i) →
    (rk i S < rk i T ↔ rk j S < rk j T) ∧ (L ≠ W → (rk i S < rk i o ↔ rk j L < rk j W)) ∧
    (rk i o < rk i T ↔ rk j o < rk j T) ∧ (L = W → ∀ x y, rk i x < rk i y ↔ rk j x < rk j y) := by
  decide +kernel

/-! ### From utilities to rankings -/

variable {u P}

lemma srank_iff (hu : Function.Injective u) {x y : Fin 3} : srank u x < srank u y ↔ u y < u x := by
  refine ⟨fun h => ?_, srank_lt⟩
  rcases lt_trichotomy (u x) (u y) with h' | h' | h'
  · exact absurd h (lt_asymm (srank_lt h'))
  · rw [hu h'] at h; exact absurd h (lt_irrefl _)
  · exact h'

lemma ite_le {d : ℝ} (hd : 0 < d) (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then d else -d) ≤ (if b then d else -d) ↔ (a → b)) ∧
      ((if a then d else -d) = (if b then d else -d) ↔ (a ↔ b)) := by
  refine ⟨?_, ?_⟩ <;> by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb] <;>
    linarith

lemma dF_val (hu : Function.Injective u) (π : Fin 3 → Fin 3) :
    dF u P π = if (π P.S < π P.T ↔ srank u P.S < srank u P.T) then |u P.S - u P.T| / 2
      else -(|u P.S - u P.T| / 2) := by
  simp only [srank_iff hu]
  unfold dF
  rcases lt_or_gt_of_ne (hu.ne P_TS.symm) with h | h
  · rw [abs_of_neg (by linarith)]
    by_cases hp : π P.S < π P.T <;> simp [hp, not_lt.2 h.le]; ring
  · rw [abs_of_pos (by linarith)]
    by_cases hp : π P.S < π P.T <;> simp [hp, h]; ring

lemma dE_val (hu : Function.Injective u) (hLW : P.L ≠ P.W) (π : Fin 3 → Fin 3) :
    dE u P π = if (π P.S < π P.o ↔ srank u P.L < srank u P.W) then |u P.L - u P.W| / 2
      else -(|u P.L - u P.W| / 2) := by
  simp only [srank_iff hu]
  unfold dE
  rcases lt_or_gt_of_ne (hu.ne hLW) with h | h
  · rw [abs_of_neg (by linarith)]
    by_cases hp : π P.S < π P.o <;> simp [hp, not_lt.2 h.le]; ring
  · rw [abs_of_pos (by linarith)]
    by_cases hp : π P.S < π P.o <;> simp [hp, h]; ring

lemma inv_eq (hu : Function.Injective u) (π : Fin 3 → Fin 3) : inv u π = invO (srank u) π :=
  congrArg Finset.card (Finset.filter_congr fun q _ => by rw [srank_iff hu])

/-- A best reply satisfies the condition on rankings. -/
theorem best_ord (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π) :
    BestR (srank u) P.T P.S P.o P.L P.W π := by
  intro k
  obtain ⟨h1, h2⟩ := hb.2 _ (rk_inj k)
  have hdF := ite_le (d := |u P.S - u P.T| / 2) (by
    have := abs_pos.2 (sub_ne_zero.2 (hu.ne (P_TS (P := P)).symm)); linarith) (rk k P.S < rk k P.T ↔ srank u P.S < srank u P.T)
    (π P.S < π P.T ↔ srank u P.S < srank u P.T)
  rw [dF_val hu, dF_val hu] at h1 h2
  refine ⟨hdF.1.1 h1, fun hF => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (hdF.2.2 hF)
  rw [← inv_eq hu, ← inv_eq hu]
  by_cases hLW : P.L = P.W
  · refine ⟨fun h => absurd hLW h, fun _ => h4 ?_⟩
    simp [dE, hLW]
  · have hdE := ite_le (d := |u P.L - u P.W| / 2) (by
      have := abs_pos.2 (sub_ne_zero.2 (hu.ne hLW)); linarith) (rk k P.S < rk k P.o ↔ srank u P.L < srank u P.W)
      (π P.S < π P.o ↔ srank u P.L < srank u P.W)
    rw [dE_val hu hLW, dE_val hu hLW] at h3 h4
    refine ⟨fun _ => hdE.1.1 h3, fun h => h4 (hdE.2.2 ?_)⟩
    rcases h with h | h
    · exact absurd h hLW
    · exact h

/-- **Proposition 1.** -/
theorem best_reply (hu : Function.Injective u) {π : Fin 3 → Fin 3} (hb : Best u P π) :
    (π P.S < π P.T ↔ u P.T < u P.S) ∧ (P.L ≠ P.W → (π P.S < π P.o ↔ u P.W < u P.L)) ∧
      (π P.o < π P.T ↔ u P.T < u P.o) ∧ (P.L = P.W → ∀ x y, π x < π y ↔ u y < u x) := by
  obtain ⟨i, rfl⟩ := rk_cover hb.1
  obtain ⟨j, hj⟩ := rk_cover (srank_inj hu)
  have h := best_ord hu hb
  rw [hj] at h
  have := ord_best i j P.L P.W P.T P.S P.o P_TS P_To P_So P.hL P.hW h
  simp only [← hj, srank_iff hu] at this
  exact this

/-! ### Proposition 2 -/

variable {V : Type*} [Fintype V] {U : V → Fin 3 → ℝ} {Bl : V → Fin 3 → Fin 3}

/-- A self-confirming poll: the order T > M > B by first preferences, S beating
    o, L the strict winner of S against T, W the strict winner of o against T. -/
def SelfConfirming (Bl : V → Fin 3 → Fin 3) (P : Poll) : Prop :=
  nf Bl P.M < nf Bl P.T ∧ nf Bl P.B < nf Bl P.M ∧ cnt Bl P.o P.S < cnt Bl P.S P.o ∧
    cnt Bl P.T P.S ≠ cnt Bl P.S P.T ∧
    (if cnt Bl P.T P.S < cnt Bl P.S P.T then P.S else P.T) = P.L ∧
    cnt Bl P.T P.o ≠ cnt Bl P.o P.T ∧
    (if cnt Bl P.T P.o < cnt Bl P.o P.T then P.o else P.T) = P.W

lemma cnt_eq {x y a b : Fin 3} (h : ∀ i, Bl i x < Bl i y ↔ U i b < U i a) : cnt Bl x y = N U a b :=
  congrArg Finset.card (Finset.filter_congr fun i _ => h i)

lemma rev {π : Fin 3 → Fin 3} (hπ : Function.Injective π) {v : Fin 3 → ℝ}
    (hv : Function.Injective v) {x y a b : Fin 3} (hxy : x ≠ y) (hab : a ≠ b)
    (h : π x < π y ↔ v b < v a) : π y < π x ↔ v a < v b := by
  constructor
  · intro h'
    exact lt_of_le_of_ne (not_lt.1 fun h'' => lt_asymm h' (h.2 h'')) (hv.ne hab)
  · intro h'
    exact lt_of_le_of_ne (not_lt.1 fun h'' => lt_asymm h' (h.1 h'')) (hπ.ne hxy.symm)

/-- The case L = S, W = T is never self-confirming: S gets the first
    preference of every voter who prefers S to T, a majority. -/
theorem no_selfConfirming_of_cycle (hu : ∀ i, Function.Injective (U i))
    (hb : ∀ i, Best (U i) P (Bl i)) (hL : P.L = P.S) (hW : P.W = P.T) :
    ¬ SelfConfirming Bl P := by
  rintro ⟨h1, h2, -, h4, h5, -⟩
  have hLW : P.L ≠ P.W := by rw [hL, hW]; exact P_TS.symm
  have hST := cnt_eq (fun i => (best_reply (hu i) (hb i)).1)
  have hTS := cnt_eq (fun i => rev (hb i).1 (hu i) P_TS.symm P_TS.symm (best_reply (hu i) (hb i)).1)
  have hbeat : cnt Bl P.T P.S < cnt Bl P.S P.T := by
    by_contra hn; rw [ite_eq_right hn] at h5; exact P_TS (h5.trans hL)
  have hle : N U P.S P.T ≤ nf Bl P.S := Finset.card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    obtain ⟨b1, b2, -, -⟩ := best_reply (hu i) (hb i)
    have hT : Bl i P.S < Bl i P.T := b1.2 hi
    have ho : Bl i P.S < Bl i P.o := (b2 hLW).2 (by rw [hL, hW]; exact hi)
    by_contra h0
    have : Bl i P.T = Bl i P.o := Fin.ext (by
      have := Fin.pos_iff_ne_zero.2 h0
      simp only [Fin.lt_def] at hT ho this
      omega)
    exact P_To ((hb i).1 this)
  have h3 := nf_three (B := Bl) (P_TS (P := P)) (P_To (P := P)) (P_So (P := P)) fun i => (hb i).1
  have hN := N_add (U := U) hu (P_TS (P := P)).symm
  have hS : nf Bl P.S < nf Bl P.T := by
    rcases P.hSo with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  rw [hST, hTS] at hbeat
  omega

/-- **Proposition 2**: the winner of a self-confirming poll is the Condorcet
    winner. -/
theorem condorcet (hu : ∀ i, Function.Injective (U i)) (hb : ∀ i, Best (U i) P (Bl i))
    (hs : SelfConfirming Bl P) : ∀ x, x ≠ P.L → N U x P.L < N U P.L x := by
  have hST := cnt_eq (fun i => (best_reply (hu i) (hb i)).1)
  have hTS := cnt_eq (fun i => rev (hb i).1 (hu i) P_TS.symm P_TS.symm (best_reply (hu i) (hb i)).1)
  have hoT := cnt_eq (fun i => (best_reply (hu i) (hb i)).2.2.1)
  have hTo := cnt_eq (fun i => rev (hb i).1 (hu i) P_To.symm P_To.symm (best_reply (hu i) (hb i)).2.2.1)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have hx : ∀ x, x = P.T ∨ x = P.S ∨ x = P.o := fun x => three _ _ _ x P_TS P_To P_So
  rcases P.hL with hL | hL
  · rcases P.hW with hW | hW
    · -- L = S, W = o
      have hLW : P.L ≠ P.W := by rw [hL, hW]; exact P_So
      have hSo := cnt_eq (fun i => by
        have := ((best_reply (hu i) (hb i)).2.1 hLW); rw [hL, hW] at this; exact this)
      have hoS := cnt_eq (fun i => by
        have := ((best_reply (hu i) (hb i)).2.1 hLW); rw [hL, hW] at this
        exact rev (hb i).1 (hu i) P_So P_So this)
      intro x hxL
      rw [hL] at hxL ⊢
      rcases hx x with rfl | rfl | rfl
      · by_contra hn; rw [ite_eq_right (by rw [hST, hTS]; omega)] at h5
        exact P_TS (h5.trans hL)
      · exact absurd rfl hxL
      · rw [hSo, hoS] at h3; exact h3
    · exact absurd ⟨h1, h2, h3, h4, h5, h6, h7⟩ (no_selfConfirming_of_cycle hu hb hL hW)
  · -- L = T
    intro x hxL
    rw [hL] at hxL ⊢
    rcases hx x with rfl | rfl | rfl
    · exact absurd rfl hxL
    · by_contra hn
      rw [ite_eq_left (by rw [hST, hTS]; omega)] at h5
      exact P_TS (hL.symm.trans h5.symm) |>.elim
    · by_contra hn
      have hlt : cnt Bl P.T P.o < cnt Bl P.o P.T := by rw [hoT, hTo] at h6 ⊢; omega
      rw [ite_eq_left hlt] at h7
      have hLW : P.L ≠ P.W := by rw [hL, ← h7]; exact P_To
      have hSo := cnt_eq (fun i => by
        have := ((best_reply (hu i) (hb i)).2.1 hLW); rw [hL, ← h7] at this; exact this)
      have hoS := cnt_eq (fun i => by
        have := ((best_reply (hu i) (hb i)).2.1 hLW); rw [hL, ← h7] at this
        exact rev (hb i).1 (hu i) P_So P_To this)
      rw [hSo, hoS] at h3
      omega

end BTRPlurality
