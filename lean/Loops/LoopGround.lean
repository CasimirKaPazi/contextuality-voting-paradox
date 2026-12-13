/-
  *Runs, Models and Grounds of a Loop* (`notes/loops/runs-models-grounds.md`), Sections 5 and 7,
  Propositions 7 to 9 and 12: two programs that answer what the other
  does to them, followed by nested runs with a bound.

  Setting. A program is known through its response `r : V → V`, the answer it gives to what
  the other does to it. The pair forms a loop with monodromy `rp ∘ rq`. `ans rp rq dp dq k`
  is the pair of answers with a bound of k nested runs, where a program that has no run left
  answers by its default.

  * `ans_even_fst`, `ans_even_snd`, `ans_odd_fst`, `ans_odd_snd`: with bound 2m the answer of
    the first is the m-th iterate of the monodromy applied to its own default; with bound
    2m + 1 it is its response to the m-th iterate of the other monodromy applied to the
    other's default.
  * `ground_of_section`: a default that is a section is the answer at every even bound.
  * `section_of_stable`: if the answer is the same at bounds 2m and 2m + 2, it is a section.
    `never_stable`: on a loop without section the answer changes with every two further runs.
  * `ans_of_const`: against a program that answers the same to everything, the answer from
    bound 2 on is the response to that answer, whatever the defaults.
  * `mirror`: for two programs that copy, the answer is the default reached at the bottom:
    the own one at even bounds and the other's at odd ones.
  * `mirror_same`, `mirror_exploited`: two copying programs with the same default end on it at
    every bound; with different defaults, at even bounds on both sides each plays its own.
  * `run_none`, `run_of_const`: without defaults (`none` at the bottom) no bound gives an
    answer if both responses need the other's answer, whether or not the loop has a section;
    a response that does not need it gives one from bound 2 on.
  * `henkin_values`, `goedel_values`: with the three values provable, true and not provable,
    false, the sentence that says of itself that it is provable can be provable or false, and
    the one that says of itself that it is not provable can only be true and not provable.

  Not here: Löb's theorem, which excludes the value false for the first sentence
  (`ProgramCooperation.lean` has it as a hypothesis); programs that draw at random
  (`GroundedCooperation.lean`); a model in which the bound counts steps and not nested runs.
-/

module

public import Mathlib

@[expose] public section

namespace LoopGround

variable {V : Type*}

/-- Answers of the two programs with a bound of k nested runs. -/
def ans (rp rq : V → V) (dp dq : V) : ℕ → V × V
  | 0 => (dp, dq)
  | k + 1 => (rp (ans rp rq dp dq k).2, rq (ans rp rq dp dq k).1)

theorem ans_two (rp rq : V → V) (dp dq : V) (k : ℕ) :
    ans rp rq dp dq (k + 2) =
      (rp (rq (ans rp rq dp dq k).1), rq (rp (ans rp rq dp dq k).2)) := rfl

theorem ans_even (rp rq : V → V) (dp dq : V) (m : ℕ) :
    ans rp rq dp dq (2 * m) = ((rp ∘ rq)^[m] dp, (rq ∘ rp)^[m] dq) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, ans_two, ih]
    simp [Function.iterate_succ_apply']

theorem ans_even_fst (rp rq : V → V) (dp dq : V) (m : ℕ) :
    (ans rp rq dp dq (2 * m)).1 = (rp ∘ rq)^[m] dp := by rw [ans_even]

theorem ans_even_snd (rp rq : V → V) (dp dq : V) (m : ℕ) :
    (ans rp rq dp dq (2 * m)).2 = (rq ∘ rp)^[m] dq := by rw [ans_even]

theorem ans_odd_fst (rp rq : V → V) (dp dq : V) (m : ℕ) :
    (ans rp rq dp dq (2 * m + 1)).1 = rp ((rq ∘ rp)^[m] dq) := by
  show rp (ans rp rq dp dq (2 * m)).2 = _
  rw [ans_even]

theorem ans_odd_snd (rp rq : V → V) (dp dq : V) (m : ℕ) :
    (ans rp rq dp dq (2 * m + 1)).2 = rq ((rp ∘ rq)^[m] dp) := by
  show rq (ans rp rq dp dq (2 * m)).1 = _
  rw [ans_even]

/-- A default that is a section of the loop is the answer at every even bound. -/
theorem ground_of_section (rp rq : V → V) (dp dq : V) (h : rp (rq dp) = dp) (m : ℕ) :
    (ans rp rq dp dq (2 * m)).1 = dp := by
  rw [ans_even_fst]
  exact Function.iterate_fixed h m

/-- An answer that two further runs do not change is a section. -/
theorem section_of_stable (rp rq : V → V) (dp dq : V) (m : ℕ)
    (h : (ans rp rq dp dq (2 * m + 2)).1 = (ans rp rq dp dq (2 * m)).1) :
    rp (rq (ans rp rq dp dq (2 * m)).1) = (ans rp rq dp dq (2 * m)).1 := by
  rw [ans_two] at h
  exact h

/-- On a loop without section the answer changes with every two further runs. -/
theorem never_stable (rp rq : V → V) (dp dq : V) (hno : ∀ x, rp (rq x) ≠ x) (m : ℕ) :
    (ans rp rq dp dq (2 * m + 2)).1 ≠ (ans rp rq dp dq (2 * m)).1 :=
  fun h => hno _ (section_of_stable rp rq dp dq m h)

/-- Against a program that answers the same to everything. -/
theorem ans_of_const (rp : V → V) (c dp dq : V) (k : ℕ) :
    ans rp (fun _ => c) dp dq (k + 2) = (rp c, c) := rfl

/-- Two programs that copy: the answer is the default reached at the bottom. -/
theorem mirror (dp dq : V) (m : ℕ) :
    ans id id dp dq (2 * m) = (dp, dq) ∧ ans id id dp dq (2 * m + 1) = (dq, dp) := by
  have h : ans (id : V → V) id dp dq (2 * m) = (dp, dq) := by
    rw [ans_even]; simp
  refine ⟨h, ?_⟩
  show ((ans id id dp dq (2 * m)).2, (ans id id dp dq (2 * m)).1) = _
  rw [h]

theorem mirror_same (d : V) (k : ℕ) : ans id id d d k = (d, d) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact (mirror d d m).1
  · exact (mirror d d m).2

/-- Two programs that copy, with different defaults, each asked at an even bound: each plays
its own default. With defaults C and D the first is exploited. -/
theorem mirror_exploited (dp dq : V) (m n : ℕ) :
    (ans id id dp dq (2 * m)).1 = dp ∧ (ans id id dp dq (2 * n)).2 = dq := by
  rw [(mirror dp dq m).1, (mirror dp dq n).1]
  exact ⟨rfl, rfl⟩

/-- Nested runs without defaults: at the bottom there is no answer. -/
def run (rp rq : Option V → Option V) : ℕ → Option V × Option V
  | 0 => (none, none)
  | k + 1 => (rp (run rp rq k).2, rq (run rp rq k).1)

/-- If both responses need the other's answer, no bound gives one. -/
theorem run_none (rp rq : Option V → Option V) (hp : rp none = none) (hq : rq none = none)
    (k : ℕ) : run rp rq k = (none, none) := by
  induction k with
  | zero => rfl
  | succ k ih => show (rp (run rp rq k).2, rq (run rp rq k).1) = _; rw [ih]; simp [hp, hq]

/-- A response that does not need the other's answer gives one from bound 2 on. -/
theorem run_of_const (rp : Option V → Option V) (c : V) (k : ℕ) :
    run rp (fun _ => some c) (k + 2) = (rp (some c), some c) := rfl

/-- Three values of a sentence in a sound proof system. -/
inductive Val | provable | trueOnly | false
  deriving DecidableEq

def Val.holds : Val → Prop
  | .false => False
  | _ => True

def Val.proved : Val → Prop
  | .provable => True
  | _ => False

/-- "I am provable": provable, or false. -/
theorem henkin_values (v : Val) : (v.holds ↔ v.proved) ↔ (v = .provable ∨ v = .false) := by
  cases v <;> simp [Val.holds, Val.proved]

/-- "I am not provable": true and not provable. -/
theorem goedel_values (v : Val) : (v.holds ↔ ¬ v.proved) ↔ v = .trueOnly := by
  cases v <;> simp [Val.holds, Val.proved]

end LoopGround
