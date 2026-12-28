/-
  *A Shared Goal Cannot Be Defined from Inside* (`papers/drafts/shared-goal.md`), Theorem 2 (b),
  and Section 6 of *What Cannot Be Defined from Inside* (`notes/alignment/undefinability.md`):
  procedures without a bound on their length.

  A procedure among the participants `Fin n` goes in stages. At each stage every participant
  names a number, which may stand for a vote, a proposal or a new rule, and all see it afterwards. A
  history (`Hist n`) is the list of what was named so far. The procedure is a computable map
  `rule : Hist n → Option X`; `none` means that it goes on, `some x` that it has ended with x.
  There is no bound on the number of stages. `Ends rule` says that every play ends.

  A strategy (`St n`) is a computable map from histories to numbers. `hist` is the course of a
  profile of strategies, `play` its outcome.

  * `no_dominant`: (a) for these procedures. If every outcome is reached, there are at least three
    and nobody is a dictator, then some participant at some ordering has no dominant strategy.
    This is Gibbard's theorem (`Gibbard73.gibbard`), which has no condition on the number of
    strategies.
  * `barrier`: (b). For that participant k and that ordering there are programs E of the others
    such that for every program M of k the following holds, with the texts of all programs as
    input: if M gives (a program of) a strategy, the others give strategies as well, and that of
    M is not a best reply to them. The programs E do not depend on M: they run whatever program k
    has. If M gives nothing, the statement says nothing; the others then wait for it.

  The step on which (b) rests is `exists_witness`: a strategy that is not dominant is refuted by
  two plays that end, so by finitely many values, and these can be found by searching
  (`check`, `search`). The others' programs run that of k, search, and answer with what they find.

  Programs are codes of Mathlib's `Nat.Partrec.Code`; `Code.evaln N` is the evaluation cut off
  at N. A pair (c, N) gives a strategy that is defined everywhere, `cut c N`, with value 0 where
  the evaluation has not ended.
-/

module

public import Strategy.Gibbard73
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Basic.Finite.Prod

@[expose] public section

namespace UnboundedRevision

open Arrow Gibbard73 Nat.Partrec Encodable

-- one encoding for each type, the one that comes with `Primcodable`
attribute [local instance high] Primcodable.toEncodable

variable {n : ℕ} {X : Type}

/-- What was named so far, stage by stage. -/
abbrev Hist (n : ℕ) := List (Fin n → ℕ)

/-- The course of a profile of strategies; it stands still once the procedure has ended. -/
def hist (rule : Hist n → Option X) (s : Fin n → Hist n → ℕ) : ℕ → Hist n
  | 0 => []
  | t + 1 => if (rule (hist rule s t)).isSome then hist rule s t
      else hist rule s t ++ [fun i => s i (hist rule s t)]

/-- Every play comes to an end. -/
def Ends (rule : Hist n → Option X) : Prop :=
  ∀ s : Fin n → Hist n → ℕ, ∃ t, (rule (hist rule s t)).isSome

theorem hist_stay {rule : Hist n → Option X} {s : Fin n → Hist n → ℕ} {t : ℕ}
    (h : (rule (hist rule s t)).isSome) : ∀ u, t ≤ u → hist rule s u = hist rule s t := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [hist, ih, ite_eq_left h]

/-- Strategies: computable maps from histories to numbers. -/
abbrev St (n : ℕ) := {f : Hist n → ℕ // Computable f}

/-- The outcome of a profile. -/
noncomputable def play (rule : Hist n → Option X) (he : Ends rule) (s : Fin n → St n) : X :=
  (rule (hist rule (fun i => (s i).1) (he fun i => (s i).1).choose)).get
    (he fun i => (s i).1).choose_spec

theorem play_eq {rule : Hist n → Option X} (he : Ends rule) {s : Fin n → St n} {t : ℕ} {x : X}
    (h : rule (hist rule (fun i => (s i).1) t) = some x) : play rule he s = x := by
  have h1 := (he fun i => (s i).1).choose_spec
  have h2 : (rule (hist rule (fun i => (s i).1) t)).isSome := by rw [h]; rfl
  have e : hist rule (fun i => (s i).1) (he fun i => (s i).1).choose
      = hist rule (fun i => (s i).1) t := by
    rcases le_total t (he fun i => (s i).1).choose with c | c
    · exact hist_stay h2 _ c
    · exact (hist_stay h1 _ c).symm
  unfold play
  apply Option.get_of_eq_some
  rw [e, h]

theorem play_spec {rule : Hist n → Option X} (he : Ends rule) (s : Fin n → St n) :
    ∃ t, ∀ u, t ≤ u → rule (hist rule (fun i => (s i).1) u) = some (play rule he s) := by
  refine ⟨(he fun i => (s i).1).choose, fun u hu => ?_⟩
  rw [hist_stay (he fun i => (s i).1).choose_spec u hu]
  exact (Option.some_get _).symm

/-! ### (a) No strategy that is always right -/

/-- The procedure as a game form in Gibbard's sense. -/
noncomputable def form (rule : Hist n → Option X) (he : Ends rule) (allX : List X)
    (hallX : ∀ x, x ∈ allX) (onto : ∀ x, ∃ s, play rule he s = x) (a b c : X) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : GameForm X (Fin n) (St n) :=
  ⟨allX, hallX, List.finRange n, List.mem_finRange, play rule he, onto, a, b, c, hab, hac, hbc⟩

theorem no_dominant [DecidableEq X] (rule : Hist n → Option X) (he : Ends rule) (allX : List X)
    (hallX : ∀ x, x ∈ allX) (onto : ∀ x, ∃ s, play rule he s = x) (a b c : X) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hnd : ∀ k, ¬ IsDictator (play rule he) k) :
    ∃ (k : Fin n) (P : Rel X), IsOrdering P ∧ ∀ t : St n, ¬ Dominant (play rule he) P k t := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := gibbard (form rule he allX hallX onto a b c hab hac hbc)
    (fun P hP k => hc k P hP)
  exact hnd k hk

/-! ### Strategies given by programs -/

/-- c evaluated for N steps, with 0 where this gives nothing. -/
def cut (c : Code) (N : ℕ) (h : Hist n) : ℕ := (Code.evaln N c (encode h)).getD 0

/-- c is a program of the strategy s. -/
def Prog (c : Code) (s : St n) : Prop := ∀ h, Code.eval c (encode h) = Part.some (s.1 h)

theorem exists_prog (s : St n) : ∃ c, Prog c s := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 s.2
  refine ⟨c, fun h => ?_⟩
  rw [hc]
  simp

theorem prog_unique {c : Code} {s s' : St n} (h : Prog c s) (h' : Prog c s') : s = s' := by
  apply Subtype.ext
  funext x
  exact Part.some_injective ((h x).symm.trans (h' x))

theorem evaln_prim : Primrec fun a : (ℕ × Code) × Hist n => Code.evaln a.1.1 a.1.2 (encode a.2) :=
  Code.primrec_evaln.comp (Primrec.pair Primrec.fst (Primrec.encode.comp Primrec.snd))

theorem cut_comp (c : Code) (N : ℕ) : Computable (cut (n := n) c N) :=
  (Primrec.option_getD.comp (evaln_prim.comp (Primrec.pair (Primrec.const (N, c)) Primrec.id))
    (Primrec.const 0)).to_comp

/-- What all name after h, if k names x and the others follow the cut programs r. -/
def move (k : Fin n) (x : ℕ) (r : Fin n → Code) (N : ℕ) (h : Hist n) : Fin n → ℕ :=
  fun i => if i = k then x else cut (r i) N h

/-- The course in which k follows c, cut off at N, and the others the cut programs r. It gives
    nothing if c needs more than N steps on the way. -/
def sim (rule : Hist n → Option X) (k : Fin n) (c : Code) (r : Fin n → Code) (N : ℕ) :
    ℕ → Option (Hist n)
  | 0 => some []
  | t + 1 => (sim rule k c r N t).bind fun h =>
      bif (rule h).isSome then some h
      else (Code.evaln N c (encode h)).map fun x => h ++ [move k x r N h]

theorem sim_sound {rule : Hist n → Option X} {k : Fin n} {c : Code} {r : Fin n → Code} {N : ℕ}
    (s : Fin n → Hist n → ℕ) (hk : ∀ h x, x ∈ Code.evaln N c (encode h) → s k h = x)
    (hr : ∀ i, i ≠ k → s i = cut (r i) N) :
    ∀ t h, sim rule k c r N t = some h → hist rule s t = h := by
  intro t
  induction t with
  | zero => intro h hh; simpa [sim, hist] using hh
  | succ t ih =>
    intro h hh
    simp only [sim, Option.bind_eq_some_iff] at hh
    obtain ⟨g, hg, hh⟩ := hh
    rw [hist, ih g hg]
    cases hd : (rule g).isSome with
    | true => simpa [hd] using hh
    | false =>
      simp only [hd, Bool.cond_false, Option.map_eq_some_iff] at hh
      obtain ⟨x, hx, rfl⟩ := hh
      simp only [Bool.false_eq_true, ite_false]
      congr 2
      funext i
      by_cases hi : i = k
      · subst hi; simp [move, hk g x hx]
      · simp [move, hi, hr i hi]

theorem sim_complete {rule : Hist n → Option X} (k : Fin n) (c : Fin n → Code) (s : Fin n → St n)
    (hc : ∀ i, Prog (c i) (s i)) (t : ℕ) :
    ∃ N₀, ∀ N, N₀ ≤ N → sim rule k (c k) c N t = some (hist rule (fun i => (s i).1) t) := by
  induction t with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨N₀, h₀⟩ := ih
    set g := hist rule (fun i => (s i).1) t with hg
    have hv : ∀ i, ∃ N, (s i).1 g ∈ Code.evaln N (c i) (encode g) := fun i =>
      Code.evaln_complete.1 (by rw [hc i g]; exact Part.mem_some _)
    choose L hL using hv
    refine ⟨max N₀ (Finset.univ.sup L), fun N hN => ?_⟩
    have hi : ∀ i, Code.evaln N (c i) (encode g) = some ((s i).1 g) := fun i =>
      Code.evaln_mono ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans hN))
        (hL i)
    rw [sim, h₀ N ((le_max_left _ _).trans hN), hist, ← hg]
    cases hd : (rule g).isSome with
    | true => simp [hd]
    | false =>
      simp only [Option.bind_some, hd, Bool.cond_false, hi k, Option.map_some, Bool.false_eq_true,
        ite_false]
      congr 3
      funext i
      by_cases h : i = k
      · subst h; simp [move]
      · simp [move, h, cut, hi i]

/-! ### The search -/

/-- What is searched for: programs r of the others, a program of a better strategy, the number
    of steps at which they are cut off, and a stage. -/
abbrev Wit (n : ℕ) := ((Fin n → Code) × Code) × (ℕ × ℕ)

/-- Both plays have ended by the stage, and the second ends better. -/
def check (rule : Hist n → Option X) (P : Rel X) (k : Fin n) (c : Code) (w : Wit n) : Bool :=
  (((sim rule k c w.1.1 w.2.1 w.2.2).bind rule).bind fun x =>
    ((sim rule k w.1.2 w.1.1 w.2.1 w.2.2).bind rule).map fun y => P y x).getD false

/-- A strategy that is not dominant is refuted by finitely many values. -/
theorem exists_witness {rule : Hist n → Option X} (he : Ends rule) {P : Rel X} {k : Fin n}
    {c : Code} {b : St n} (hc : Prog c b) (hb : ¬ Dominant (play rule he) P k b) :
    ∃ w, check rule P k c w = true := by
  simp only [Dominant, not_forall, Bool.not_eq_false] at hb
  obtain ⟨s, hs⟩ := hb
  choose p hp using fun i => exists_prog (s i)
  -- the play with b, and the play with the better strategy s k
  let q : Fin n → Code := fun i => if i = k then c else p i
  have hq : ∀ i, Prog (q i) (upd s k b i) := by
    intro i
    by_cases h : i = k
    · simp only [q, upd, h, ite_true]; exact hc
    · simp only [q, upd, h, ite_false]; exact hp i
  obtain ⟨t₁, h₁⟩ := play_spec he (upd s k b)
  obtain ⟨t₂, h₂⟩ := play_spec he s
  obtain ⟨N₁, g₁⟩ := sim_complete (rule := rule) k q _ hq (max t₁ t₂)
  obtain ⟨N₂, g₂⟩ := sim_complete (rule := rule) k p _ hp (max t₁ t₂)
  have same : ∀ (d : Code) (N t : ℕ), sim rule k d q N t = sim rule k d p N t := by
    intro d N t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hm : ∀ x h, move k x q N h = move k x p N h := by
        intro x h
        funext i
        by_cases hi : i = k <;> simp [move, q, hi]
      simp only [sim, ih, hm]
  refine ⟨((p, p k), (max N₁ N₂, max t₁ t₂)), ?_⟩
  have e₁ := g₁ _ (le_max_left N₁ N₂)
  have e₂ := g₂ _ (le_max_right N₁ N₂)
  have hqk : q k = c := by simp [q]
  rw [same, hqk] at e₁
  simp only [check, e₁, e₂, Option.bind_some, h₁ _ (le_max_left t₁ t₂),
    h₂ _ (le_max_right t₁ t₂), Option.map_some, Option.getD_some, hs]

/-- What the search accepts does refute the strategy. -/
theorem check_sound {rule : Hist n → Option X} (he : Ends rule) {P : Rel X} {k : Fin n}
    {c : Code} {b : St n} (hc : Prog c b) {w : Wit n} (hw : check rule P k c w = true)
    (s : Fin n → St n) (hk : s k = b)
    (hs : ∀ i, i ≠ k → (s i).1 = cut (w.1.1 i) w.2.1) :
    ∃ t : St n, P (play rule he (upd s k t)) (play rule he s) = true := by
  obtain ⟨⟨r, d⟩, N, t⟩ := w
  simp only [check] at hw
  rcases hx : (sim rule k c r N t).bind rule with _ | x
  · simp [hx] at hw
  rcases hy : (sim rule k d r N t).bind rule with _ | y
  · simp [hx, hy] at hw
  simp only [hx, hy, Option.bind_some, Option.map_some, Option.getD_some] at hw
  obtain ⟨g, hg, hgx⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨g', hg', hgy⟩ := Option.bind_eq_some_iff.1 hy
  have p₁ : play rule he s = x := by
    refine play_eq he (t := t) ?_
    rw [sim_sound (fun i => (s i).1) (fun h z hz => ?_) hs t g hg, hgx]
    have := Code.evaln_sound hz
    rw [hc h] at this
    simp only [hk]
    exact (Part.mem_some_iff.1 this).symm
  have p₂ : play rule he (upd s k ⟨cut d N, cut_comp d N⟩) = y := by
    refine play_eq he (t := t) ?_
    rw [sim_sound (fun i => (upd s k ⟨cut d N, cut_comp d N⟩ i).1) (fun h z hz => ?_)
      (fun i hi => ?_) t g' hg', hgy]
    · have hz' : Code.evaln N d (encode h) = some z := hz
      simp [upd, cut, hz']
    · simp only [upd, hi, ite_false]; exact hs i hi
  exact ⟨_, by rw [p₁, p₂]; exact hw⟩

/-! ### The search is computable -/

section Computable

variable [Primcodable X] [Finite X]

seal sim

theorem move_prim (k : Fin n) :
    Primrec fun a : (ℕ × (Fin n → Code)) × (ℕ × Hist n) => move k a.1.1 a.1.2 a.2.1 a.2.2 := by
  apply Primrec.fin_curry.2
  have hr : Primrec fun p : ((ℕ × (Fin n → Code)) × (ℕ × Hist n)) × Fin n => p.1.1.2 p.2 :=
    Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hN : Primrec fun p : ((ℕ × (Fin n → Code)) × (ℕ × Hist n)) × Fin n => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hh : Primrec fun p : ((ℕ × (Fin n → Code)) × (ℕ × Hist n)) × Fin n => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const k))
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.option_getD.comp (evaln_prim.comp (Primrec.pair (Primrec.pair hN hr) hh))
      (Primrec.const 0))

/-- One stage of `sim`, as a function of what it depends on. -/
def next (rule : Hist n → Option X) (k : Fin n) (a : (Code × (Fin n → Code)) × (ℕ × ℕ))
    (h : Hist n) : Option (Hist n) :=
  bif (rule h).isSome then some h
  else (Code.evaln a.2.1 a.1.1 (encode h)).map fun x => h ++ [move k x a.1.2 a.2.1 h]

omit [Finite X] in
theorem next_computable {rule : Hist n → Option X} (hrule : Computable rule) (k : Fin n) :
    Computable₂ (next rule k) := by
  have h1 : Computable fun p : ((Code × (Fin n → Code)) × (ℕ × ℕ)) × Hist n =>
      (rule p.2).isSome := Primrec.option_isSome.to_comp.comp (hrule.comp Computable.snd)
  have h2 : Primrec fun p : ((Code × (Fin n → Code)) × (ℕ × ℕ)) × Hist n =>
      Code.evaln p.1.2.1 p.1.1.1 (encode p.2) :=
    evaln_prim.comp (Primrec.pair (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
  have h3 : Primrec fun q : (((Code × (Fin n → Code)) × (ℕ × ℕ)) × Hist n) × ℕ =>
      move k q.2 q.1.1.1.2 q.1.1.2.1 q.1.2 :=
    (move_prim k).comp (Primrec.pair
      (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.fst.comp
        (Primrec.fst.comp Primrec.fst))))
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst)))
  have h4 : Primrec₂ fun (p : ((Code × (Fin n → Code)) × (ℕ × ℕ)) × Hist n) (x : ℕ) =>
      p.2 ++ [move k x p.1.1.2 p.1.2.1 p.2] :=
    Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) h3
  exact Computable.cond h1 (Computable.option_some.comp Computable.snd)
    (Primrec.option_map h2 h4).to_comp

omit [Primcodable X] [Finite X] in
theorem sim_eq (rule : Hist n → Option X) (k : Fin n) (a : (Code × (Fin n → Code)) × (ℕ × ℕ))
    (t : ℕ) : sim rule k a.1.1 a.1.2 a.2.1 t
      = Nat.rec (motive := fun _ => Option (Hist n)) (some [])
          (fun _ o => o.bind (next rule k a)) t := by
  induction t with
  | zero => rw [sim]; rfl
  | succ t ih => rw [sim, ih]; rfl

omit [Finite X] in
theorem sim_computable {rule : Hist n → Option X} (hrule : Computable rule) (k : Fin n) :
    Computable fun a : (Code × (Fin n → Code)) × (ℕ × ℕ) =>
      sim rule k a.1.1 a.1.2 a.2.1 a.2.2 := by
  have step : Computable₂ fun (a : (Code × (Fin n → Code)) × (ℕ × ℕ))
      (y : ℕ × Option (Hist n)) => y.2.bind (next rule k a) :=
    Computable.option_bind (Computable.snd.comp Computable.snd)
      ((next_computable hrule k).comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  exact (Computable.nat_rec (Computable.snd.comp Computable.snd)
    (Computable.const (some [])) step).of_eq fun a => (sim_eq rule k a _).symm

theorem check_computable {rule : Hist n → Option X} (hrule : Computable rule) (P : Rel X)
    (k : Fin n) : Computable₂ (check rule P k) := by
  have h1 : Computable fun p : Code × Wit n => (sim rule k p.1 p.2.1.1 p.2.2.1 p.2.2.2).bind rule :=
    Computable.option_bind ((sim_computable hrule k).comp
      (Computable.pair (Computable.pair Computable.fst
        (Computable.fst.comp (Computable.fst.comp Computable.snd)))
        (Computable.snd.comp Computable.snd))) (hrule.comp Computable.snd).to₂
  have h2 : Computable fun p : Code × Wit n =>
      (sim rule k p.2.1.2 p.2.1.1 p.2.2.1 p.2.2.2).bind rule :=
    Computable.option_bind ((sim_computable hrule k).comp
      (Computable.pair (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.snd))
        (Computable.fst.comp (Computable.fst.comp Computable.snd)))
        (Computable.snd.comp Computable.snd))) (hrule.comp Computable.snd).to₂
  have hP : Computable fun q : X × X => P q.2 q.1 := (Primrec.dom_finite _).to_comp
  apply Computable.option_getD _ (Computable.const false)
  apply Computable.option_bind h1
  exact Computable.option_map (h2.comp Computable.fst)
    (hP.comp (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)).to₂

/-- Look for a refutation of the strategy with program c. -/
def search (rule : Hist n → Option X) (P : Rel X) (k : Fin n) (c : Code) : Part (Wit n) :=
  Nat.rfindOpt fun m => (decode (α := Wit n) m).bind fun w =>
    bif check rule P k c w then some w else none

theorem search_partrec {rule : Hist n → Option X} (hrule : Computable rule) (P : Rel X)
    (k : Fin n) : Partrec (search rule P k) := by
  apply Partrec.rfindOpt
  apply Computable.option_bind (Computable.decode.comp Computable.snd)
  exact Computable.cond ((check_computable hrule P k).comp
    (Computable.fst.comp Computable.fst) Computable.snd)
    (Computable.option_some.comp Computable.snd) (Computable.const none)

omit [Finite X] [Primcodable X] in
theorem search_sound {rule : Hist n → Option X} {P : Rel X} {k : Fin n} {c : Code} {w : Wit n}
    (h : w ∈ search rule P k c) : check rule P k c w = true := by
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec h
  obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.1 hm
  cases hc : check rule P k c v with
  | true => simp only [hc, Bool.cond_true, Option.some.injEq] at hv; rw [← hv, hc]
  | false => simp [hc] at hv

omit [Finite X] [Primcodable X] in
theorem search_dom {rule : Hist n → Option X} {P : Rel X} {k : Fin n} {c : Code}
    (h : ∃ w, check rule P k c w = true) : (search rule P k c).Dom := by
  obtain ⟨w, hw⟩ := h
  exact Nat.rfindOpt_dom.2 ⟨encode w, w, by simp [hw]⟩

/-! ### (b) The barrier -/

/-- On the texts of all programs D, the program c gives a program of the strategy s. -/
def Gives (c : Code) (D : Fin n → Code) (s : St n) : Prop :=
  ∃ d : Code, encode d ∈ Code.eval c (encode D) ∧ Prog d s

/-- The programs of all: M for participant k, E for the others. -/
def withProg (E : Fin n → Code) (k : Fin n) (M : Code) : Fin n → Code :=
  fun i => if i = k then M else E i

theorem exists_cutter : ∃ u : Code, ∀ (a : Code × ℕ) (h : Hist n),
    Code.eval (Code.curry u (encode a)) (encode h) = Part.some (cut a.1 a.2 h) := by
  have hf : Computable fun p : (Code × ℕ) × Hist n => cut p.1.1 p.1.2 p.2 :=
    (Primrec.option_getD.comp (evaln_prim.comp (Primrec.pair (Primrec.pair
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (Primrec.const 0)).to_comp
  obtain ⟨u, hu⟩ := Code.exists_code.1 hf
  refine ⟨u, fun a h => ?_⟩
  have e : (decode (encode (a, h)) : Option ((Code × ℕ) × Hist n)) = some (a, h) := encodek _
  rw [Code.eval_curry, hu]
  change (Part.ofOption (decode (encode (a, h)) : Option ((Code × ℕ) × Hist n))).bind _ = _
  rw [e]
  simp

/-- (b) for a participant without a dominant strategy. -/
theorem barrier_at {rule : Hist n → Option X} (hrule : Computable rule) (he : Ends rule)
    {P : Rel X} {k : Fin n} (hb : ∀ b : St n, ¬ Dominant (play rule he) P k b) :
    ∃ E : Fin n → Code, ∀ M : Code, ∀ b : St n, Gives M (withProg E k M) b →
      ∃ s : Fin n → St n, s k = b ∧ (∀ i, Gives (withProg E k M i) (withProg E k M) (s i)) ∧
        ∃ t : St n, P (play rule he (upd s k t)) (play rule he s) = true := by
  obtain ⟨u, hu⟩ := exists_cutter (n := n)
  -- the program of participant i: run the program of k on the same input, search, answer
  let prog : ℕ → Code := fun e => ((decode (α := Fin n → Code) e).map fun D => D k).getD Code.zero
  have hprog : Computable prog := by
    apply Computable.option_getD _ (Computable.const _)
    exact Computable.option_map Computable.decode
      (Computable.fin_app.comp Computable.snd (Computable.const k)).to₂
  have hE : ∀ i : Fin n, Partrec fun e : ℕ => (Code.eval (prog e) e).bind fun m =>
      (search rule P k (Denumerable.ofNat Code m)).map fun w =>
        encode (Code.curry u (encode (w.1.1 i, w.2.1))) := by
    intro i
    refine Partrec.bind (Code.eval_part.comp hprog Computable.id) ?_
    refine Partrec.map ((search_partrec hrule P k).comp
      ((Computable.ofNat Code).comp Computable.snd)) ?_
    refine Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const u)
      (Computable.encode.comp (Computable.pair ?_ ?_)))
    · exact Computable.fin_app.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))
        (Computable.const i)
    · exact Computable.fst.comp (Computable.snd.comp Computable.snd)
  choose E hEc using fun i => Code.exists_code.1 (Partrec.nat_iff.1 (hE i))
  refine ⟨E, fun M b hM => ?_⟩
  have hp : prog (encode (withProg E k M)) = M := by simp [prog, withProg]
  obtain ⟨d, hd, hdb⟩ := hM
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (search_dom (exists_witness he hdb (hb b)))
  let s : Fin n → St n := fun i => if i = k then b else ⟨cut (w.1.1 i) w.2.1, cut_comp _ _⟩
  refine ⟨s, by simp [s], fun i => ?_, ?_⟩
  · by_cases hi : i = k
    · subst hi
      exact ⟨d, by simpa [withProg] using hd, by simpa [s] using hdb⟩
    · refine ⟨Code.curry u (encode (w.1.1 i, w.2.1)), ?_, fun h => ?_⟩
      · have hwi : withProg E k M i = E i := by simp [withProg, hi]
        rw [hwi, hEc i]
        change _ ∈ (Code.eval (prog (encode (withProg E k M))) (encode (withProg E k M))).bind _
        rw [hp]
        refine Part.mem_bind_iff.2 ⟨encode d, hd, Part.mem_map_iff _ |>.2 ⟨w, ?_, rfl⟩⟩
        rwa [Denumerable.ofNat_encode]
      · simp only [s, hi, ite_false]
        exact hu _ h
  · refine check_sound he hdb (search_sound hw) s (by simp [s]) fun i hi => ?_
    simp [s, hi]

/-- Theorem 2 (b): a computable procedure of any length that always ends, reaches at least three
    outcomes and has no dictator has a participant, an ordering and programs of the others against
    which none of her programs gives a best reply. -/
theorem barrier [DecidableEq X] (rule : Hist n → Option X) (hrule : Computable rule)
    (he : Ends rule) (onto : ∀ x, ∃ s, play rule he s = x) (a b c : X) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hnd : ∀ k, ¬ IsDictator (play rule he) k) :
    ∃ (k : Fin n) (P : Rel X), IsOrdering P ∧ ∃ E : Fin n → Code, ∀ M : Code,
      ∀ b : St n, Gives M (withProg E k M) b →
        ∃ s : Fin n → St n, s k = b ∧ (∀ i, Gives (withProg E k M i) (withProg E k M) (s i)) ∧
        ∃ t : St n, P (play rule he (upd s k t)) (play rule he s) = true := by
  obtain ⟨l, hl⟩ := Finite.exists_univ_list X
  obtain ⟨k, P, hP, hk⟩ := no_dominant rule he l hl.2 onto a b c hab hac hbc hnd
  exact ⟨k, P, hP, barrier_at hrule he hk⟩

end Computable

end UnboundedRevision
