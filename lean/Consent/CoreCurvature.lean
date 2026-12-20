/-
  Members with different concave losses: the proposition on concave and linear members of *CORE and the
  Formal Results* (`notes/consent/core-connection.md`, Section 3c).

  Outcomes are finitely many points `pos x` of a line, member j has loss h_j(|x − q_j|) with h_j concave and
  increasing on [0, ∞) and h_j(0) = 0 (`Loss`; linear losses are included). A lottery is compared with the
  random ballot by the members' expected losses.

  * `total_ge`: a weighted total of such losses that is at least c at every peak is at least c at
    every point of the line.
  * `linear_edges`: if every member at an end has linear loss and a peak lies strictly between the ends, a
    lottery on the peaks is no worse than the random ballot for anyone and better for every member who
    is not at an end. The losses of these need only be increasing.
  * `two_members`: no lottery is better than the random ballot for one of two members and no worse for the
    other.
  * `three_members`: the same for three members with distinct peaks, if the loss of a member at one of
    the two ends is strictly concave. The weights are written down, (B − b)f + be, aB + Ab − AB and
    (A − a)e + af, with a, A the loss of the left member at the other two peaks, b, B that of the right
    member and e, f that of the middle one; the middle weight is positive exactly when
    a/A + b/B > 1 (`middle_pos`), the condition of the note.

  Not here: more than three members, where the note has the statement by computation only.
-/
module

public import Mathlib
public import Consent.CoreDraw

@[expose] public section

open Finset CoreDraw

namespace CoreCurvature

/-- A loss: concave and increasing on [0, ∞), zero at zero. -/
structure Loss (h : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Set.Ici 0) h
  mono : StrictMonoOn h (Set.Ici 0)
  zero : h 0 = 0

lemma Loss.pos {h : ℝ → ℝ} (hh : Loss h) {d : ℝ} (hd : 0 < d) : 0 < h d := by
  have := hh.mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hd.le) hd
  rwa [hh.zero] at this

/-- Between two points with the peak not strictly between them the loss lies above its chord. -/
lemma Loss.chord {h : ℝ → ℝ} (hh : Loss h) {p r q w : ℝ} (hpr : p ≤ r) (hq : q ≤ p ∨ r ≤ q)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    w * h |p - q| + (1 - w) * h |r - q| ≤ h |w * p + (1 - w) * r - q| := by
  have e : |w * p + (1 - w) * r - q| = w * |p - q| + (1 - w) * |r - q| := by
    rcases hq with hq | hq
    · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  rw [e]
  exact hh.concave.2 (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (abs_nonneg _)) h0
    (by linarith) (by ring)

section

variable {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → ℝ → ℝ} {q : ι → ℝ} {l : ι → ℝ} {c : ℝ}

/-- **A weighted total of the losses is least at a peak.** -/
theorem total_ge (hh : ∀ j, Loss (h j)) (hl : ∀ j, 0 ≤ l j)
    (hc : ∀ i, c ≤ ∑ j, l j * h j |q i - q j|) (y : ℝ) : c ≤ ∑ j, l j * h j |y - q j| := by
  classical
  by_cases hlo : ∃ i, q i ≤ y
  · by_cases hhi : ∃ i, y ≤ q i
    · obtain ⟨a, ha, hamax⟩ := exists_max_image (univ.filter fun i => q i ≤ y) q
        (by obtain ⟨i, hi⟩ := hlo; exact ⟨i, by simp [hi]⟩)
      obtain ⟨b, hb, hbmin⟩ := exists_min_image (univ.filter fun i => y ≤ q i) q
        (by obtain ⟨i, hi⟩ := hhi; exact ⟨i, by simp [hi]⟩)
      simp only [mem_filter, mem_univ, true_and] at ha hb hamax hbmin
      have hab : q a ≤ q b := ha.trans hb
      obtain ⟨w, hw0, hw1, hwy⟩ : ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ w * q a + (1 - w) * q b = y := by
        rcases hab.eq_or_lt with e | hlt
        · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
        · have hd : 0 < q b - q a := by linarith
          refine ⟨(q b - y) / (q b - q a), div_nonneg (by linarith) hd.le,
            (div_le_one hd).2 (by linarith), ?_⟩
          field_simp
          ring
      calc c ≤ w * ∑ j, l j * h j |q a - q j| + (1 - w) * ∑ j, l j * h j |q b - q j| := by
            nlinarith [hc a, hc b]
        _ = ∑ j, l j * (w * h j |q a - q j| + (1 - w) * h j |q b - q j|) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun j _ => by ring
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
            rw [← hwy]
            refine (hh j).chord hab ?_ hw0 hw1
            rcases le_total (q j) y with hj | hj
            · exact Or.inl (hamax j hj)
            · exact Or.inr (hbmin j hj)) (hl j)
    · push Not at hhi
      obtain ⟨b, -, hb⟩ := exists_max_image univ q univ_nonempty
      refine (hc b).trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hl j))
      refine (hh j).mono.monotoneOn (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (abs_nonneg _)) ?_
      rw [abs_of_nonneg (by linarith [hb j (mem_univ j)]), abs_of_nonneg (by linarith [hhi j])]
      linarith [hhi b]
  · push Not at hlo
    obtain ⟨a, -, ha⟩ := exists_min_image univ q univ_nonempty
    refine (hc a).trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hl j))
    refine (hh j).mono.monotoneOn (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (abs_nonneg _)) ?_
    rw [abs_of_nonpos (by linarith [ha j (mem_univ j)]), abs_of_nonpos (by linarith [hlo j])]
    linarith [hlo a]

variable {X : Type*} [Fintype X]

/-- The expected loss of member j under the random ballot. -/
noncomputable def ballot (h : ι → ℝ → ℝ) (q : ι → ℝ) (j : ι) : ℝ :=
  (∑ i, h j |q i - q j|) / Fintype.card ι

/-- With positive weights under which every peak has the same total, no lottery that is no worse than the
random ballot for every member is better for any. -/
theorem no_gain (hh : ∀ j, Loss (h j)) (hl : ∀ j, 0 < l j)
    (hc : ∀ i, ∑ j, l j * h j |q i - q j| = c) (pos : X → ℝ) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, L x = 1) (hle : ∀ j, eu L (fun x => h j |pos x - q j|) ≤ ballot h q j) (j : ι) :
    eu L (fun x => h j |pos x - q j|) = ballot h q j := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : c ≤ ∑ j, l j * eu L (fun x => h j |pos x - q j|) := by
    have e : ∑ j, l j * eu L (fun x => h j |pos x - q j|) =
        ∑ x, L x * ∑ j, l j * h j |pos x - q j| := by
      unfold eu
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
    rw [e]
    calc c = ∑ x, L x * c := by rw [← sum_mul, hL1, one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (total_ge hh (fun j => (hl j).le) (fun i => (hc i).ge) _) (hL0 x)
  have h2 : ∑ j, l j * ballot h q j = c := by
    have e : ∑ j, l j * ballot h q j = (∑ i, ∑ j, l j * h j |q i - q j|) / Fintype.card ι := by
      unfold ballot
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun j _ => by rw [← mul_sum]; ring
    rw [e, sum_congr rfl fun i _ => hc i, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have h3 : ∀ j ∈ univ, l j * eu L (fun x => h j |pos x - q j|) ≤ l j * ballot h q j :=
    fun j _ => mul_le_mul_of_nonneg_left (hle j) (hl j).le
  have h4 := (sum_eq_sum_iff_of_le h3).1 (le_antisymm (sum_le_sum h3) (by rw [h2]; exact h1))
    j (mem_univ j)
  exact mul_left_cancel₀ (hl j).ne' h4

end

variable {X : Type*} [Fintype X]

/-- **Part 2: two members cannot improve on the random ballot.** -/
theorem two_members {h : Fin 2 → ℝ → ℝ} (hh : ∀ j, Loss (h j)) {q : Fin 2 → ℝ} (hq : q 0 < q 1)
    (pos : X → ℝ) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hle : ∀ j, eu L (fun x => h j |pos x - q j|) ≤ ballot h q j) (j : Fin 2) :
    eu L (fun x => h j |pos x - q j|) = ballot h q j := by
  have hd : 0 < q 1 - q 0 := by linarith
  have e1 : |q 1 - q 0| = q 1 - q 0 := abs_of_pos hd
  have e2 : |q 0 - q 1| = q 1 - q 0 := by rw [abs_sub_comm, e1]
  refine no_gain (l := ![h 1 (q 1 - q 0), h 0 (q 1 - q 0)])
    (c := h 0 (q 1 - q 0) * h 1 (q 1 - q 0)) hh (fun j => ?_) (fun i => ?_) pos hL0 hL1 hle j
  · fin_cases j
    · exact (hh 1).pos hd
    · exact (hh 0).pos hd
  · fin_cases i
    · simp [Fin.sum_univ_two, e2, (hh 0).zero]
    · simp [Fin.sum_univ_two, e1, (hh 1).zero, mul_comm]

/-- The weight of the middle member is positive exactly under the condition of the note. -/
lemma middle_pos {a A b B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < a * B + A * b - A * B ↔ 1 < a / A + b / B := by
  rw [div_add_div _ _ hA.ne' hB.ne', lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- A concave loss at part of a distance is at least that part of it, and more if it is strictly concave. -/
lemma Loss.part {h : ℝ → ℝ} (hh : Loss h) {t D : ℝ} (ht : 0 < t) (htD : t < D) :
    h D * t ≤ h t * D ∧ (StrictConcaveOn ℝ (Set.Ici 0) h → h D * t < h t * D) := by
  have hD : 0 < D := ht.trans htD
  have e : (t / D) • D + (1 - t / D) • (0 : ℝ) = t := by
    simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
  have w0 : 0 < t / D := by positivity
  have w1 : 0 < 1 - t / D := by rw [sub_pos, div_lt_one hD]; exact htD
  have e2 : h D * t = t / D * h D * D := by field_simp
  constructor
  · have := hh.concave.2 (Set.mem_Ici.2 hD.le) (Set.mem_Ici.2 le_rfl) w0.le w1.le (by ring)
    rw [e, hh.zero, smul_zero, add_zero, smul_eq_mul] at this
    rw [e2]
    exact mul_le_mul_of_nonneg_right this hD.le
  · intro hs
    have := hs.2 (Set.mem_Ici.2 hD.le) (Set.mem_Ici.2 le_rfl) hD.ne' w0 w1 (by ring)
    rw [e, hh.zero, smul_zero, add_zero, smul_eq_mul] at this
    rw [e2]
    exact mul_lt_mul_of_pos_right this hD

/-- **Part 3: three members cannot improve on the random ballot if a member at an end has strictly concave
loss.** -/
theorem three_members {h : Fin 3 → ℝ → ℝ} (hh : ∀ j, Loss (h j)) {q : Fin 3 → ℝ} (h01 : q 0 < q 1)
    (h12 : q 1 < q 2)
    (hs : StrictConcaveOn ℝ (Set.Ici 0) (h 0) ∨ StrictConcaveOn ℝ (Set.Ici 0) (h 2))
    (pos : X → ℝ) {L : X → ℝ} (hL0 : ∀ x, 0 ≤ L x) (hL1 : ∑ x, L x = 1)
    (hle : ∀ j, eu L (fun x => h j |pos x - q j|) ≤ ballot h q j) (j : Fin 3) :
    eu L (fun x => h j |pos x - q j|) = ballot h q j := by
  have t0 : 0 < q 1 - q 0 := by linarith
  have s0 : 0 < q 2 - q 1 := by linarith
  have D0 : 0 < q 2 - q 0 := by linarith
  have e10 : |q 1 - q 0| = q 1 - q 0 := abs_of_pos t0
  have e01 : |q 0 - q 1| = q 1 - q 0 := by rw [abs_sub_comm, e10]
  have e21 : |q 2 - q 1| = q 2 - q 1 := abs_of_pos s0
  have e12 : |q 1 - q 2| = q 2 - q 1 := by rw [abs_sub_comm, e21]
  have e20 : |q 2 - q 0| = q 2 - q 0 := abs_of_pos D0
  have e02 : |q 0 - q 2| = q 2 - q 0 := by rw [abs_sub_comm, e20]
  obtain ⟨a, ha⟩ : ∃ a, a = h 0 (q 1 - q 0) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = h 0 (q 2 - q 0) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = h 2 (q 2 - q 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = h 2 (q 2 - q 0) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = h 1 (q 1 - q 0) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = h 1 (q 2 - q 1) := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ (hh 0).pos t0
  have A0 : 0 < A := hA ▸ (hh 0).pos D0
  have b0 : 0 < b := hb ▸ (hh 2).pos s0
  have B0 : 0 < B := hB ▸ (hh 2).pos D0
  have e0 : 0 < e := he ▸ (hh 1).pos t0
  have f0 : 0 < f := hf ▸ (hh 1).pos s0
  have aA : a < A := by
    rw [ha, hA]; exact (hh 0).mono (Set.mem_Ici.2 t0.le) (Set.mem_Ici.2 D0.le) (by linarith)
  have bB : b < B := by
    rw [hb, hB]; exact (hh 2).mono (Set.mem_Ici.2 s0.le) (Set.mem_Ici.2 D0.le) (by linarith)
  have hmid : 0 < a * B + A * b - A * B := by
    obtain ⟨p1, p1'⟩ := (hh 0).part t0 (show q 1 - q 0 < q 2 - q 0 by linarith)
    obtain ⟨p2, p2'⟩ := (hh 2).part s0 (show q 2 - q 1 < q 2 - q 0 by linarith)
    rw [← ha, ← hA] at p1 p1'
    rw [← hb, ← hB] at p2 p2'
    have key : 0 < (a * B + A * b - A * B) * (q 2 - q 0) := by
      have id : (a * B + A * b - A * B) * (q 2 - q 0) =
          B * (a * (q 2 - q 0) - A * (q 1 - q 0)) + A * (b * (q 2 - q 0) - B * (q 2 - q 1)) := by
        ring
      rw [id]
      rcases hs with hs | hs
      · exact add_pos_of_pos_of_nonneg (mul_pos B0 (by linarith [p1' hs]))
          (mul_nonneg A0.le (by linarith))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg B0.le (by linarith))
          (mul_pos A0 (by linarith [p2' hs]))
    exact (mul_pos_iff_of_pos_right D0).1 key
  refine no_gain (l := ![(B - b) * f + b * e, a * B + A * b - A * B, (A - a) * e + a * f])
    (c := A * b * e + a * B * f) hh (fun j => ?_) (fun i => ?_) pos hL0 hL1 hle j
  · fin_cases j
    · exact add_pos (mul_pos (by linarith) f0) (mul_pos b0 e0)
    · exact hmid
    · exact add_pos (mul_pos (by linarith) e0) (mul_pos a0 f0)
  · fin_cases i
    · simp [Fin.sum_univ_three, e01, e02, (hh 0).zero, ← hB, ← he]; ring
    · simp [Fin.sum_univ_three, e10, e12, (hh 1).zero, ← ha, ← hb]; ring
    · simp [Fin.sum_univ_three, e20, e21, (hh 2).zero, ← hA, ← hf]; ring

/-! ### Linear losses at the edges -/

/-- The random ballot with mass a moved from l to c and mass b from r to d. -/
noncomputable def moved {ι : Type*} [Fintype ι] [DecidableEq ι] (l c r d : ι) (a b : ℝ) (i : ι) : ℝ :=
  1 / Fintype.card ι - (if i = l then a else 0) + (if i = c then a else 0) -
    (if i = r then b else 0) + (if i = d then b else 0)

lemma moved_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (l c r d : ι) (a b : ℝ) (f : ι → ℝ) :
    ∑ i, moved l c r d a b i * f i =
      (∑ i, f i) / Fintype.card ι + a * (f c - f l) + b * (f d - f r) := by
  simp only [moved, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  ring

/-- **Part 1.** If every member at an end has linear loss and some peak lies strictly between the ends, a
lottery on the peaks is no worse than the random ballot for any member and better for every member
who is not at an end. -/
theorem linear_edges {ι : Type*} [Fintype ι] {h : ι → ℝ → ℝ} (hh : ∀ j, StrictMonoOn (h j) (Set.Ici 0))
    {q : ι → ℝ} {l r m : ι} (hl : ∀ j, q l ≤ q j) (hr : ∀ j, q j ≤ q r) (hlm : q l < q m)
    (hmr : q m < q r)
    (hlin : ∀ j, q j = q l ∨ q j = q r → ∃ s, ∀ d, 0 ≤ d → h j d = s * d) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ j, ∑ i, w i * h j |q i - q j| ≤ ballot h q j) ∧
      ∀ j, q j ≠ q l → q j ≠ q r → ∑ i, w i * h j |q i - q j| < ballot h q j := by
  classical
  have : Nonempty ι := ⟨l⟩
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the peaks next to the ends
  obtain ⟨c, hc, hcmin⟩ := exists_min_image (univ.filter fun i => q l < q i) q ⟨m, by simp [hlm]⟩
  obtain ⟨d, hd, hdmax⟩ := exists_max_image (univ.filter fun i => q i < q r) q ⟨m, by simp [hmr]⟩
  simp only [mem_filter, mem_univ, true_and] at hc hd hcmin hdmax
  have hC : 0 < q c - q l := by linarith
  have hD : 0 < q r - q d := by linarith
  have hlr : q l < q r := hlm.trans hmr
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (Fintype.card ι * ((q c - q l) + (q r - q d))) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have hcap : t * (q c - q l) + t * (q r - q d) = 1 / Fintype.card ι := by
    rw [ht]; field_simp
  have a0 : 0 < t * (q r - q d) := mul_pos t0 hD
  have b0 : 0 < t * (q c - q l) := mul_pos t0 hC
  have strict : ∀ j, q j ≠ q l → q j ≠ q r →
      ∑ i, moved l c r d (t * (q r - q d)) (t * (q c - q l)) i * h j |q i - q j| <
        ballot h q j := by
    intro j h1 h2
    have g1 : q c ≤ q j := hcmin j (lt_of_le_of_ne (hl j) h1.symm)
    have g2 : q j ≤ q d := hdmax j (lt_of_le_of_ne (hr j) h2)
    have k1 : h j |q c - q j| < h j |q l - q j| :=
      hh j (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (abs_nonneg _)) (by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
    have k2 : h j |q d - q j| < h j |q r - q j| :=
      hh j (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (abs_nonneg _)) (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
    rw [moved_sum]
    unfold ballot
    nlinarith [mul_pos a0 (sub_pos.2 k1), mul_pos b0 (sub_pos.2 k2)]
  refine ⟨moved l c r d (t * (q r - q d)) (t * (q c - q l)), fun i => ?_, ?_, fun j => ?_, strict⟩
  · have hne : ¬ (i = l ∧ i = r) := by
      rintro ⟨rfl, h2⟩; rw [h2] at hlr; exact lt_irrefl _ hlr
    have n0 : (0 : ℝ) < 1 / Fintype.card ι := by positivity
    unfold moved
    by_cases h1 : i = l
    · have h2 : i ≠ r := fun h2 => hne ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_right h2]
      split_ifs <;> linarith
    · rw [ite_eq_right h1]
      split_ifs <;> linarith
  · have := moved_sum l c r d (t * (q r - q d)) (t * (q c - q l)) fun _ => 1
    simp only [mul_one, sub_self, mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul] at this
    rw [this, div_self hn0.ne']
  · by_cases h1 : q j = q l
    · obtain ⟨s, hs⟩ := hlin j (Or.inl h1)
      rw [moved_sum, hs _ (abs_nonneg _), hs _ (abs_nonneg _), hs _ (abs_nonneg _),
        hs _ (abs_nonneg _), h1, sub_self, abs_zero, abs_of_pos hC,
        abs_of_nonneg (by linarith [hl d]), abs_of_pos (by linarith : 0 < q r - q l)]
      unfold ballot
      rw [h1]
      exact le_of_eq (by ring)
    · by_cases h2 : q j = q r
      · obtain ⟨s, hs⟩ := hlin j (Or.inr h2)
        rw [moved_sum, hs _ (abs_nonneg _), hs _ (abs_nonneg _), hs _ (abs_nonneg _),
          hs _ (abs_nonneg _), h2, sub_self, abs_zero, abs_of_nonpos (by linarith [hr c]),
          abs_of_nonpos (by linarith : q l - q r ≤ 0), abs_of_nonpos (by linarith : q d - q r ≤ 0)]
        unfold ballot
        rw [h2]
        exact le_of_eq (by ring)
      · exact (strict j h1 h2).le

end CoreCurvature
