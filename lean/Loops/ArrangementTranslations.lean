/-
  Translations between arrangements, with variables that read nothing: *More than Loops*
  (`notes/loops/more-than-loops.md`, Section 5), Propositions 5 and 6, and the constants in
  Proposition 10 of *Numbers on Loops* (`notes/loops/numbers-on-loops.md`, Section 3).

  A system has contexts `N`, variables `E`, values `A`; `vars v e` says that the variable e is in
  the context v, `Sat v x` that the assignment x satisfies v. In a translation every variable of
  the target reads a variable of the source or nothing (`read`), and turns the value read into its
  own (`f`), or is a constant (`k`); `carry` is the assignment that comes out. For every context
  w of the target a context `κ w` of the source contains all variables read, and where it is
  satisfied so is w (`IsTranslation`).

  * `reads_every_context`: the deciding step of **Proposition 5**. If every context but any one
    can be satisfied in the source, and the target has no section, then `κ` reaches every context
    of the source: carry the assignment that misses C alone; it misses some w, and `κ w` is C.
    `prop5`: so a connected arrangement of n contexts translates only into systems without section
    that have at least n contexts.
  * `prop6b`: **Proposition 6 (b)**. If every context of an arrangement asks for a sum of three
    or more variables, it translates into no system without section whose contexts have at most
    two variables each, whatever they ask for.
  * `prop6a`: **Proposition 6 (a)**. A loop of n contexts translates into an arrangement with a
    closed path of k ≥ n contexts, none repeated, when a homomorphism sends the total of the
    loop to that of the arrangement.
  * `LoopTranslation`, `no_constants`: in a translation between loops of one-to-one steps, a
    constant gives constants all round, and they are a section. `prop10_constants`: so
    Proposition 10 of *Numbers on Loops* holds with constants allowed.

  Differences from the notes. Proposition 5 needs neither the losses nor that the source stays
  connected without a context; the note's proof goes through the losses. Proposition 6 (b) is
  wider than the note, which has loops of one-to-one steps as the target, and does not use that
  the variables of a context read variables of one context.
-/
module

public import Mathlib
public import Loops.MoreThanLoops
public import Loops.Translations

@[expose] public section

open Finset

namespace ArrangementTranslations

open MoreThanLoops

/-! ### Systems and translations -/

section General

variable {N E A N' E' B : Type*}

/-- The assignment that comes out of a translation. -/
def carry (read : E' → Option E) (f : E' → A → B) (k : E' → B) (x : E → A) (e' : E') : B :=
  match read e' with
  | some e => f e' (x e)
  | none => k e'

/-- A translation, with variables that read nothing. -/
def IsTranslation (vars : N → E → Prop) (Sat : N → (E → A) → Prop) (vars' : N' → E' → Prop)
    (Sat' : N' → (E' → B) → Prop) (read : E' → Option E) (f : E' → A → B) (k : E' → B)
    (κ : N' → N) : Prop :=
  ∀ w, (∀ e' e, vars' w e' → read e' = some e → vars (κ w) e) ∧
    ∀ x, Sat (κ w) x → Sat' w (carry read f k x)

/-- **Proposition 5, the deciding step.** -/
theorem reads_every_context {vars : N → E → Prop} {Sat : N → (E → A) → Prop}
    {vars' : N' → E' → Prop} {Sat' : N' → (E' → B) → Prop} {read : E' → Option E}
    {f : E' → A → B} {k : E' → B} {κ : N' → N}
    (hT : IsTranslation vars Sat vars' Sat' read f k κ)
    (hS : ∀ C, ∃ x, ∀ v, v ≠ C → Sat v x) (h0 : ¬∃ y, ∀ w, Sat' w y) :
    Function.Surjective κ := fun C => by
  obtain ⟨x, hx⟩ := hS C
  by_contra hC
  push Not at hC
  exact h0 ⟨carry read f k x, fun w => (hT w).2 x (hx _ (hC w))⟩

end General

/-! ### Arrangements of sums: Propositions 5 and 6 (b) -/

section Sums

variable {N E A N' E' B : Type*} [Fintype N] [DecidableEq N] [Fintype E] [AddCommGroup A]

/-- The variables of a context of an arrangement. -/
def ends (src tgt : E → N) (v : N) (e : E) : Prop := src e = v ∨ tgt e = v

/-- **Proposition 5.** -/
theorem prop5 [Fintype N'] {src tgt : E → N} (hc : Connected src tgt) (c : N → A)
    {vars' : N' → E' → Prop} {Sat' : N' → (E' → B) → Prop} {read : E' → Option E}
    {f : E' → A → B} {k : E' → B} {κ : N' → N}
    (hT : IsTranslation (ends src tgt) (fun v x => total src tgt x v = c v) vars' Sat' read f k κ)
    (h0 : ¬∃ y, ∀ w, Sat' w y) : Fintype.card N ≤ Fintype.card N' :=
  Fintype.card_le_of_surjective κ (reads_every_context hT (fun C => by
    obtain ⟨x, hx, -⟩ := all_but_one hc c C
    exact ⟨x, hx⟩) h0)

omit [Fintype N] in
lemma total_single [DecidableEq E] (src tgt : E → N) (e : E) (a : A) (v : N) :
    total src tgt (Pi.single e a) v = (if src e = v then a else 0) - if tgt e = v then a else 0 := by
  rw [total, sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · simp

omit [Fintype N] in
/-- **Proposition 6 (b).** -/
theorem prop6b [Nonempty A] {src tgt : E → N} (c : N → A)
    (h3 : ∀ v, ∀ p q : Option E, ∃ e, some e ≠ p ∧ some e ≠ q ∧
      ((src e = v ∧ tgt e ≠ v) ∨ (src e ≠ v ∧ tgt e = v)))
    {vars' : N' → E' → Prop} {Sat' : N' → (E' → B) → Prop}
    (hloc : ∀ w y y', (∀ e, vars' w e → y e = y' e) → Sat' w y → Sat' w y')
    (h2 : ∀ w, ∃ p q, ∀ e, vars' w e → e = p ∨ e = q)
    {read : E' → Option E} {f : E' → A → B} {k : E' → B} {κ : N' → N}
    (hT : IsTranslation (ends src tgt) (fun v x => total src tgt x v = c v) vars' Sat' read f k κ) :
    ∃ y, ∀ w, Sat' w y := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨carry read f k fun _ => a, fun w => ?_⟩
  obtain ⟨p, q, hpq⟩ := h2 w
  obtain ⟨e, hp, hq, he⟩ := h3 (κ w) (read p) (read q)
  -- a third variable takes up what the sum asks for
  obtain ⟨d, hd⟩ : ∃ d, total src tgt ((fun _ => a) + Pi.single e d) (κ w) = c (κ w) := by
    rcases he with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · exact ⟨c (κ w) - total src tgt (fun _ => a) (κ w), by
        rw [total_add, total_single]; simp [h1, h1']⟩
    · exact ⟨total src tgt (fun _ => a) (κ w) - c (κ w), by
        rw [total_add, total_single]; simp [h1, h1']⟩
  refine hloc w _ _ (fun e' he' => ?_) ((hT w).2 _ hd)
  have hne : ∀ r, read e' = some r → r ≠ e := fun r hr h => by
    subst h
    rcases hpq e' he' with rfl | rfl
    · exact hp hr.symm
    · exact hq hr.symm
  unfold carry
  split
  · rename_i r hr
    simp [hne r hr]
  · rfl

end Sums

/-! ### A loop along a closed path: Proposition 6 (a) -/

section Path

variable {N E A B : Type*} [Fintype N] [DecidableEq N] [Fintype E] [AddCommGroup A]
  [AddCommGroup B]

/-- The sum of the first i steps of a loop. -/
def part {n : ℕ} (c : ZMod n → A) (i : ℕ) : A := ∑ j ∈ range i, c j

lemma part_all {n : ℕ} [NeZero n] (c : ZMod n → A) : part c n = ∑ i, c i := by
  unfold part
  refine sum_bij (fun j _ => (j : ZMod n)) (fun _ _ => mem_univ _) (fun i hi j hj h => ?_)
    (fun i _ => ⟨i.val, by simpa using ZMod.val_lt i, by simp⟩) fun _ _ => rfl
  rw [mem_range] at hi hj
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- **Proposition 6 (a).** The contexts `v 0, …, v (k − 1)` are different and follow each other
round a closed path along the variables `e 0, …, e (k − 1)`. -/
theorem prop6a {src tgt : E → N} (hc : Connected src tgt) (c' : N → B) {n k : ℕ} [NeZero n]
    (hnk : n ≤ k) (c : ZMod n → A) (φ : A →+ B) (hφ : φ (∑ i, c i) = ∑ v, c' v)
    (v : ℕ → N) (e : ℕ → E) (hv : ∀ i < k, ∀ j < k, v i = v j → i = j) (hk : v k = v 0)
    (he : ∀ i < k, ∀ j < k, e i = e j → i = j)
    (hve : ∀ i < k, (src (e i) = v i ∧ tgt (e i) = v (i + 1)) ∨
      (src (e i) = v (i + 1) ∧ tgt (e i) = v i)) :
    ∃ read f b κ, IsTranslation (fun (i : ZMod n) j => j = i ∨ j = i + 1)
      (fun i (x : ZMod n → A) => x (i + 1) = x i + c i) (ends src tgt)
      (fun w y => total src tgt y w = c' w) read f b κ := by
  classical
  have hn : 0 < n := Nat.pos_of_neZero n
  have hk0 : 0 < k := hn.trans_le hnk
  obtain ⟨y₀, hy₀, hy₀'⟩ := all_but_one hc c' (v 0)
  -- the variable of the loop that the i-th variable of the path reads
  let r : ℕ → ℕ := fun i => min i (n - 1)
  let s : ℕ → B → B := fun i b => if src (e i) = v i ∧ tgt (e i) = v (i + 1) then b else -b
  let u : (ZMod n → A) → ℕ → B := fun x i => φ (x (r i : ℕ) - part c (r i))
  let y : (ZMod n → A) → E → B := fun x => y₀ + ∑ i ∈ range k, Pi.single (e i) (s i (u x i))
  let read : E → Option (ZMod n) := fun e' =>
    if h : ∃ i < k, e i = e' then some ((r h.choose : ℕ) : ZMod n) else none
  let f : E → A → B := fun e' a =>
    if h : ∃ i < k, e i = e' then y₀ e' + s h.choose (φ (a - part c (r h.choose))) else 0
  let κ : N → ZMod n := fun w =>
    if h : ∃ i, i + 1 < n ∧ v (i + 1) = w then ((h.choose : ℕ) : ZMod n) else ((n - 1 : ℕ) : ZMod n)
  have choose_e : ∀ i < k, ∀ h : ∃ j < k, e j = e i, h.choose = i := fun i hi h =>
    he _ h.choose_spec.1 _ hi h.choose_spec.2
  have κ_low : ∀ i, i + 1 < n → κ (v (i + 1)) = (i : ℕ) := fun i hi => by
    have h : ∃ j, j + 1 < n ∧ v (j + 1) = v (i + 1) := ⟨i, hi, rfl⟩
    have := hv _ (by have := h.choose_spec.1; omega) _ (by omega) h.choose_spec.2
    simp only [κ, dite_eq_left h]
    congr 1; omega
  have κ_high : ∀ i < k, (i = 0 ∨ n ≤ i) → κ (v i) = (n - 1 : ℕ) := fun i hi h' => by
    have h : ¬∃ j, j + 1 < n ∧ v (j + 1) = v i := by
      rintro ⟨j, hj, hj'⟩
      have := hv _ (by omega) _ hi hj'
      omega
    simp only [κ, dite_eq_right h]
  have last : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
    have : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by rw [Nat.sub_add_cancel hn, ZMod.natCast_self]
    simpa using this
  have hcarry : ∀ x, carry read f y₀ x = y x := fun x => by
    funext e'
    have hy : y x e' = y₀ e' + ∑ i ∈ range k, (Pi.single (e i) (s i (u x i)) : E → B) e' := by
      simp [y, Finset.sum_apply]
    rw [hy]
    by_cases h : ∃ i < k, e i = e'
    · obtain ⟨i, hi, rfl⟩ := h
      have h : ∃ j < k, e j = e i := ⟨i, hi, rfl⟩
      have hr : read (e i) = some ((r i : ℕ) : ZMod n) := by
        simp only [read, dite_eq_left h, choose_e i hi h]
      simp only [carry, hr]
      rw [sum_eq_single i]
      · simp only [f, dite_eq_left h, choose_e i hi h, Pi.single_eq_same, u]
      · intro j hj hne
        refine Pi.single_eq_of_ne (fun h' => hne ?_) _
        exact he _ (mem_range.1 hj) _ hi h'.symm
      · intro h'; exact absurd (mem_range.2 hi) h'
    · have hr : read e' = none := by simp only [read, dite_eq_right h]
      simp only [carry, hr]
      rw [sum_eq_zero, add_zero]
      intro j hj
      exact Pi.single_eq_of_ne (fun h' => h ⟨j, mem_range.1 hj, h'.symm⟩) _
  have htot : ∀ x w, total src tgt (y x) w = total src tgt y₀ w +
      (∑ i ∈ range k, (if v i = w then u x i else 0) -
        ∑ i ∈ range k, if v (i + 1) = w then u x i else 0) := fun x w => by
    have key : ∀ t : Finset ℕ, t ⊆ range k →
        total src tgt (∑ i ∈ t, Pi.single (e i) (s i (u x i))) w =
          ∑ i ∈ t, ((if v i = w then u x i else 0) - if v (i + 1) = w then u x i else 0) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp [total]
      | insert i t hi ih =>
        intro ht
        rw [sum_insert hi, total_add, ih ((subset_insert _ _).trans ht), sum_insert hi,
          total_single]
        congr 1
        have hik := mem_range.1 (ht (mem_insert_self _ _))
        by_cases h1 : src (e i) = v i ∧ tgt (e i) = v (i + 1)
        · simp only [s, h1, and_self, ite_true]
        · obtain ⟨h2, h3⟩ := (hve i hik).resolve_left h1
          have hs : s i (u x i) = -u x i := ite_eq_right h1
          rw [hs, h2, h3]
          split_ifs <;> abel
    show total src tgt (y₀ + _) w = _
    rw [total_add, key _ Subset.rfl, sum_sub_distrib]
  refine ⟨read, f, y₀, κ, fun w => ⟨fun e' j he' hj => ?_, fun x hx => ?_⟩⟩
  · by_cases h : ∃ i < k, e i = e'
    · obtain ⟨i, hi, rfl⟩ := h
      have h : ∃ j < k, e j = e i := ⟨i, hi, rfl⟩
      simp only [read, dite_eq_left h, choose_e i hi h, Option.some.injEq] at hj
      subst hj
      have hw : w = v i ∨ w = v (i + 1) := by
        rcases hve i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he' with h3 | h3 <;>
          simp_all
      rcases hw with rfl | rfl
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · right
          rw [κ_high 0 hi (Or.inl rfl), last]
          simp [r]
        · by_cases hin : i < n
          · right
            obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
            rw [κ_low i hin, show r (i + 1) = i + 1 by simp only [r]; omega]
            push_cast; rfl
          · left
            rw [κ_high i hi (Or.inr (by omega)), show r i = n - 1 by simp only [r]; omega]
      · left
        by_cases hin : i + 1 < n
        · rw [κ_low i hin, show r i = i by simp only [r]; omega]
        · rw [show r i = n - 1 by simp only [r]; omega]
          by_cases hik : i + 1 < k
          · rw [κ_high _ hik (Or.inr (by omega))]
          · rw [show i + 1 = k by omega, hk, κ_high 0 hk0 (Or.inl rfl)]
    · simp only [read, dite_eq_right h] at hj
      exact absurd hj (by simp)
  · beta_reduce at hx ⊢
    rw [hcarry, htot]
    by_cases hw : ∃ i < k, v i = w
    · obtain ⟨i, hi, rfl⟩ := hw
      have e1 : ∑ j ∈ range k, (if v j = v i then u x j else 0) = u x i := by
        rw [sum_eq_single i]
        · simp
        · intro j hj hne
          exact ite_eq_right fun h => hne (hv _ (mem_range.1 hj) _ hi h)
        · intro h'; exact absurd (mem_range.2 hi) h'
      rw [e1]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have e2 : ∑ j ∈ range k, (if v (j + 1) = v 0 then u x j else 0) = u x (k - 1) := by
          rw [sum_eq_single (k - 1)]
          · rw [Nat.sub_add_cancel hk0, hk]; simp
          · intro j hj hne
            refine ite_eq_right fun h => ?_
            rw [mem_range] at hj
            have := hv _ (by omega) _ hk0 h
            omega
          · intro h'; exact absurd (mem_range.2 (by omega)) h'
        rw [e2, hy₀']
        rw [κ_high 0 hi (Or.inl rfl), last] at hx
        have h0 : r 0 = 0 := by simp [r]
        have h1 : r (k - 1) = n - 1 := by simp only [r]; omega
        have hp : part c (n - 1) + c ((n - 1 : ℕ) : ZMod n) = ∑ i, c i := by
          have := sum_range_succ (fun j : ℕ => c j) (n - 1)
          rw [Nat.sub_add_cancel hn] at this
          rw [← part_all]
          exact this.symm
        have : u x 0 - u x (k - 1) = ∑ v, c' v := by
          simp only [u, h0, h1]
          rw [← map_sub, ← hφ, ← hp]
          congr 1
          rw [Nat.cast_zero, hx]
          simp only [part, range_zero, sum_empty]
          abel
        rw [this]; abel
      · have e2 : ∑ j ∈ range k, (if v (j + 1) = v i then u x j else 0) = u x (i - 1) := by
          rw [sum_eq_single (i - 1)]
          · rw [Nat.sub_add_cancel hi0]; simp
          · intro j hj hne
            refine ite_eq_right fun h => ?_
            rw [mem_range] at hj
            by_cases hjk : j + 1 < k
            · have := hv _ hjk _ hi h
              omega
            · rw [show j + 1 = k by omega, hk] at h
              have := hv _ hk0 _ hi h
              omega
          · intro h'; exact absurd (mem_range.2 (by omega)) h'
        rw [e2, hy₀ _ fun h => by have := hv _ hi _ hk0 h; omega]
        have : u x i = u x (i - 1) := by
          obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          by_cases hin : i + 1 < n
          · rw [κ_low i hin] at hx
            simp only [u, show r (i + 1) = i + 1 by simp only [r]; omega,
              show r i = i by simp only [r]; omega]
            congr 1
            push_cast
            rw [hx, part, sum_range_succ, part]
            abel
          · simp only [u, show r (i + 1) = n - 1 by simp only [r]; omega,
              show r i = n - 1 by simp only [r]; omega]
        rw [this, sub_self, add_zero]
    · have e1 : ∑ j ∈ range k, (if v j = w then u x j else 0) = 0 :=
        sum_eq_zero fun j hj => ite_eq_right fun h => hw ⟨j, mem_range.1 hj, h⟩
      have e2 : ∑ j ∈ range k, (if v (j + 1) = w then u x j else 0) = 0 :=
        sum_eq_zero fun j hj => ite_eq_right fun h => hw (by
          rw [mem_range] at hj
          by_cases hjk : j + 1 < k
          · exact ⟨_, hjk, h⟩
          · rw [show j + 1 = k by omega, hk] at h
            exact ⟨0, hk0, h⟩)
      rw [e1, e2, sub_self, add_zero]
      exact hy₀ w fun h => hw ⟨0, hk0, h.symm⟩

end Path

/-! ### Constants in translations between loops -/

section Constants

open Translations

variable {V W : Type*} {n n' : ℕ}

/-- A translation between loops in which a variable may be a constant that reads nothing. -/
def LoopTranslation (σ : ZMod n → Equiv.Perm V) (τ : ZMod n' → Equiv.Perm W)
    (read : ZMod n' → Option (ZMod n)) (f : ZMod n' → V → W) (k : ZMod n' → W) : Prop :=
  ∀ j, ∃ i, (∀ r, read j = some r → r = i ∨ r = i + 1) ∧
    (∀ r, read (j + 1) = some r → r = i ∨ r = i + 1) ∧
    ∀ s : ZMod n → V, s (i + 1) = σ i (s i) →
      carry read f k s (j + 1) = τ j (carry read f k s j)

/-- Every value of a variable of a context occurs in an allowed assignment. -/
lemma extend_one (hn : 2 ≤ n) (σ : ZMod n → Equiv.Perm V) (i r : ZMod n) (hr : r = i ∨ r = i + 1)
    (s : ZMod n → V) : ∃ s' : ZMod n → V, s' r = s r ∧ s' (i + 1) = σ i (s' i) := by
  classical
  have : Fact (1 < n) := ⟨by omega⟩
  have hne : i + 1 ≠ i := by simp
  rcases hr with rfl | rfl
  · exact ⟨Function.update s (r + 1) (σ r (s r)), by simp [hne.symm], by simp [hne.symm]⟩
  · exact ⟨Function.update s i ((σ i)⁻¹ (s (i + 1))), by simp [hne], by simp [hne]⟩

/-- A constant at one place gives constants round the loop, and they are a section. -/
theorem no_constants (hn : 2 ≤ n) [NeZero n'] [Nonempty V] {σ : ZMod n → Equiv.Perm V}
    {τ : ZMod n' → Equiv.Perm W} {read : ZMod n' → Option (ZMod n)} {f : ZMod n' → V → W}
    {k : ZMod n' → W} (hT : LoopTranslation σ τ read f k) (h0 : ¬ HasSection τ) (j : ZMod n') :
    read j ≠ none := fun hj => by
  obtain ⟨a⟩ := ‹Nonempty V›
  have step : ∀ j, (∃ b, ∀ s, carry read f k s j = b) → ∃ b, ∀ s, carry read f k s (j + 1) = b := by
    rintro j ⟨b, hb⟩
    obtain ⟨i, -, h2, h3⟩ := hT j
    refine ⟨τ j b, fun s => ?_⟩
    cases hr : read (j + 1) with
    | none =>
      obtain ⟨s', -, hs'⟩ := extend_one hn σ i i (Or.inl rfl) s
      have := h3 s' hs'
      rw [hb] at this
      rw [← this]; simp [carry, hr]
    | some r =>
      obtain ⟨s', hs, hs'⟩ := extend_one hn σ i r (h2 r hr) s
      have := h3 s' hs'
      rw [hb] at this
      rw [← this]; simp [carry, hr, hs]
  have all : ∀ m : ℕ, ∃ b, ∀ s, carry read f k s (j + m) = b := fun m => by
    induction m with
    | zero => exact ⟨k j, fun s => by simp [carry, hj]⟩
    | succ m ih =>
      have := step _ ih
      rwa [add_assoc, ← Nat.cast_succ] at this
  have all' : ∀ j', ∃ b, ∀ s, carry read f k s j' = b := fun j' => by
    have := all (j' - j).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  choose t ht using all'
  refine h0 ⟨t, fun j' => ?_⟩
  obtain ⟨i, -, -, h3⟩ := hT j'
  obtain ⟨s', -, hs'⟩ := extend_one hn σ i i (Or.inl rfl) fun _ => a
  have := h3 s' hs'
  rwa [ht, ht] at this

/-- **Proposition 10 of *Numbers on Loops*, with constants.** -/
theorem prop10_constants (hn : 3 ≤ n) [NeZero n] [NeZero n'] [Nonempty V] [Nonempty W]
    (σ : ZMod n → Equiv.Perm V) (τ : ZMod n' → Equiv.Perm W) (h0 : ¬ HasSection τ) :
    (∃ read f k, LoopTranslation σ τ read f k) ↔
      n ≤ n' ∧ ∀ m : ℕ, 0 < m → (∃ x, (mono σ ^ m) x = x) → ∃ y, (mono τ ^ m) y = y := by
  rw [← prop10 hn σ τ h0]
  constructor
  · rintro ⟨read, f, k, hT⟩
    have hr : ∀ j, ∃ r, read j = some r := fun j =>
      Option.ne_none_iff_exists'.1 (no_constants (by omega) hT h0 j)
    choose r hr using hr
    refine ⟨r, f, fun j => ?_⟩
    obtain ⟨i, h1, h2, h3⟩ := hT j
    refine ⟨i, h1 _ (hr _), h2 _ (hr _), fun s hs => ?_⟩
    simpa [carry, hr] using h3 s hs
  · rintro ⟨read, f, hT⟩
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨fun j => some (read j), f, fun _ => w, fun j => ?_⟩
    obtain ⟨i, h1, h2, h3⟩ := hT j
    refine ⟨i, fun r hr => ?_, fun r hr => ?_, fun s hs => by simpa [carry] using h3 s hs⟩
    · cases hr; exact h1
    · cases hr; exact h2

end Constants

end ArrangementTranslations
