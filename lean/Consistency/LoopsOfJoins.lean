/-
  *Covers and Division* (`notes/consistency/covers-and-division.md`), Section
  4a: no loop shows the obstruction to consistency at eight voters.

  Setting. Three alternatives and anonymous rules, as in
  `ConsistencyCertificates.lean`. The ten profiles Q0 to Q9 of the certificate
  there are the nodes 0 to 9; the nodes 10, 11, 12 stand for any profile with
  Condorcet winner a, b, c, whose winner is fixed. A join of the list `joins`
  has its two parts and its union among these nodes. A step goes from one
  profile of a join to a profile of the same join, a walk is a chain of steps
  of any length, and `Runs s l s'` says that the joins of the walk l can be
  given admissible winners, neighbours agreeing on the profile they share,
  that begin with s and end with s'.

  * `joins_hold`: a rule that elects Condorcet winners and is consistent on
    electorates of up to eight voters satisfies every join of the list.
  * `no_choice`: no choice of winners at the ten profiles satisfies them all.
  * `loops_return`: every walk that ends where it began can be run from s back
    to s, for every winner s that no single join rules out (`dom`,
    `dom_excluded`, `dom_supported`).
  * `two_values`: for winners in {x, y}, consistency on a join says that the
    winners of the two parts and the other one of the union's are not all
    equal.

  The proof of `loops_return` follows the set of winners that can be reached;
  `reach` lists the sets that occur, as data, and `reach_step` checks that no
  step leaves the list. Not here: that `joins` contains every join among the
  ten profiles that excludes something, and the same statement for all 671
  profiles, with joins that share two profiles and with participation; these
  are computed (`scripts/consistency/loops_of_joins.py`).
-/

module

public import Mathlib
public import Consistency.ConsistencyCertificates

@[expose] public section

namespace LoopsOfJoins

open ConsistencyCertificates

/-- The joins among the ten profiles that exclude something: first part,
    second part, union, and the two parts as profiles. -/
def joins : List (Fin 13 × Fin 13 × Fin 13 × Prof × Prof) :=
  [(0, 1, 12, ![1, 0, 0, 1, 1, 0], ![1, 1, 0, 0, 0, 2]),
   (0, 2, 10, ![1, 0, 0, 1, 1, 0], ![1, 0, 2, 0, 1, 0]),
   (0, 3, 11, ![1, 0, 0, 1, 1, 0], ![1, 0, 0, 1, 0, 2]),
   (0, 4, 10, ![1, 0, 0, 1, 1, 0], ![0, 2, 1, 1, 0, 0]),
   (0, 5, 12, ![1, 0, 0, 1, 1, 0], ![0, 2, 0, 1, 1, 0]),
   (0, 6, 11, ![1, 0, 0, 1, 1, 0], ![0, 0, 0, 2, 1, 1]),
   (0, 10, 7, ![1, 0, 0, 1, 1, 0], ![0, 3, 0, 0, 0, 2]),
   (0, 11, 8, ![1, 0, 0, 1, 1, 0], ![0, 2, 3, 0, 0, 0]),
   (0, 12, 9, ![1, 0, 0, 1, 1, 0], ![0, 0, 0, 2, 0, 3]),
   (1, 3, 12, ![1, 1, 0, 0, 0, 2], ![1, 0, 0, 1, 0, 2]),
   (1, 5, 7, ![1, 1, 0, 0, 0, 2], ![0, 2, 0, 1, 1, 0]),
   (1, 6, 12, ![1, 1, 0, 0, 0, 2], ![0, 0, 0, 2, 1, 1]),
   (1, 11, 12, ![1, 1, 0, 0, 0, 2], ![0, 0, 0, 1, 0, 0]),
   (2, 3, 11, ![1, 0, 2, 0, 1, 0], ![1, 0, 0, 1, 0, 2]),
   (2, 4, 8, ![1, 0, 2, 0, 1, 0], ![0, 2, 1, 1, 0, 0]),
   (2, 5, 10, ![1, 0, 2, 0, 1, 0], ![0, 2, 0, 1, 1, 0]),
   (2, 6, 11, ![1, 0, 2, 0, 1, 0], ![0, 0, 0, 2, 1, 1]),
   (2, 12, 10, ![1, 0, 2, 0, 1, 0], ![0, 0, 0, 0, 1, 0]),
   (2, 12, 11, ![1, 0, 2, 0, 1, 0], ![0, 0, 0, 0, 0, 1]),
   (3, 5, 12, ![1, 0, 0, 1, 0, 2], ![0, 2, 0, 1, 1, 0]),
   (3, 6, 9, ![1, 0, 0, 1, 0, 2], ![0, 0, 0, 2, 1, 1]),
   (3, 10, 7, ![1, 0, 0, 1, 0, 2], ![0, 3, 0, 0, 1, 0]),
   (3, 10, 11, ![1, 0, 0, 1, 0, 2], ![1, 0, 0, 0, 0, 0]),
   (3, 10, 12, ![1, 0, 0, 1, 0, 2], ![0, 1, 0, 0, 0, 0]),
   (4, 5, 10, ![0, 2, 1, 1, 0, 0], ![0, 2, 0, 1, 1, 0]),
   (4, 12, 10, ![0, 2, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 0]),
   (5, 6, 12, ![0, 2, 0, 1, 1, 0], ![0, 0, 0, 2, 1, 1]),
   (5, 11, 8, ![0, 2, 0, 1, 1, 0], ![1, 0, 3, 0, 0, 0]),
   (5, 11, 10, ![0, 2, 0, 1, 1, 0], ![0, 0, 1, 0, 0, 0]),
   (5, 11, 12, ![0, 2, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 0]),
   (6, 10, 11, ![0, 0, 0, 2, 1, 1], ![1, 0, 0, 0, 0, 0]),
   (6, 10, 12, ![0, 0, 0, 2, 1, 1], ![0, 1, 0, 0, 0, 0])]

/-- The ten profiles. -/
def Q : Fin 10 → Prof := ![Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9]

/-- Node i stands for the profile P. -/
def Stands (i : Fin 13) (P : Prof) : Prop :=
  if h : i.val < 10 then P = Q ⟨i, h⟩ else CW P ⟨i - 10, by omega⟩

instance (i : Fin 13) (P : Prof) : Decidable (Stands i P) := by
  unfold Stands; infer_instance

/-- The winner at a node, for given winners at the ten profiles. -/
def val (f : Fin 10 → Fin 3) (i : Fin 13) : Fin 3 :=
  if h : i.val < 10 then f ⟨i, h⟩ else ⟨i - 10, by omega⟩

/-- Consistency on a join. -/
def Cons (a b c : Fin 3) : Prop := a = b → c = a

instance (a b c : Fin 3) : Decidable (Cons a b c) := by unfold Cons; infer_instance

lemma val_stands {W : Prof → Fin 3} (hD : CondDet 8 W) {i : Fin 13} {P : Prof}
    (h : Stands i P) (hs : size P ≤ 8) : val (fun k => W (Q k)) i = W P := by
  unfold Stands at h
  unfold val
  split_ifs at h ⊢ with hi
  · rw [h]
  · exact (hD P _ hs h).symm

lemma joins_stand : ∀ t ∈ joins, Stands t.1 t.2.2.2.1 ∧ Stands t.2.1 t.2.2.2.2 ∧
    Stands t.2.2.1 (t.2.2.2.1 + t.2.2.2.2) ∧ 0 < size t.2.2.2.1 ∧ 0 < size t.2.2.2.2 ∧
    size t.2.2.2.1 ≤ 8 ∧ size t.2.2.2.2 ≤ 8 ∧ size (t.2.2.2.1 + t.2.2.2.2) ≤ 8 := by
  decide +kernel

/-- Every join of the list holds for a consistent Condorcet extension. -/
theorem joins_hold {W : Prof → Fin 3} (hD : CondDet 8 W) (hC : ConsDet 8 W) :
    ∀ t ∈ joins, Cons (val (fun k => W (Q k)) t.1) (val (fun k => W (Q k)) t.2.1)
      (val (fun k => W (Q k)) t.2.2.1) := by
  intro t ht
  obtain ⟨h1, h2, h3, p1, p2, s1, s2, s3⟩ := joins_stand t ht
  rw [val_stands hD h1 s1, val_stands hD h2 s2, val_stands hD h3 s3]
  exact hC _ _ p1 p2 s3

/-- Three arms: x goes to u, v and w, each by a join with a fixed third
    member, and u, v, w are the parts and the union of one join. -/
lemma arms0 : ∀ x u v w : Fin 3, Cons x u 2 → Cons u 1 2 → Cons x v 2 → Cons v 1 2 →
    Cons u v w → Cons x 0 w → x ≠ 0 := by decide
lemma arms1 : ∀ x u v w : Fin 3, Cons x u 0 → Cons u 2 0 → Cons x v 0 → Cons v 2 0 →
    Cons u v w → Cons x 1 w → x ≠ 1 := by decide
lemma arms2 : ∀ x u v w : Fin 3, Cons x u 1 → Cons u 0 1 → Cons x v 1 → Cons v 0 1 →
    Cons u v w → Cons x 2 w → x ≠ 2 := by decide

/-- No choice of winners at the ten profiles satisfies all joins. -/
theorem no_choice : ¬ ∃ f : Fin 10 → Fin 3, ∀ t ∈ joins, Cons (val f t.1) (val f t.2.1)
    (val f t.2.2.1) := by
  rintro ⟨f, h⟩
  have g : ∀ i j k : Fin 13, (i, j, k) ∈ joins.map (fun t => (t.1, t.2.1, t.2.2.1)) →
      Cons (val f i) (val f j) (val f k) := by
    intro i j k hm
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h t ht
  have h0 := arms0 (f 0) (f 1) (f 5) (f 7) (g 0 1 12 (by decide)) (g 1 11 12 (by decide))
    (g 0 5 12 (by decide)) (g 5 11 12 (by decide)) (g 1 5 7 (by decide)) (g 0 10 7 (by decide))
  have h1 := arms1 (f 0) (f 2) (f 4) (f 8) (g 0 2 10 (by decide)) (g 2 12 10 (by decide))
    (g 0 4 10 (by decide)) (g 4 12 10 (by decide)) (g 2 4 8 (by decide)) (g 0 11 8 (by decide))
  have h2 := arms2 (f 0) (f 3) (f 6) (f 9) (g 0 3 11 (by decide)) (g 3 10 11 (by decide))
    (g 0 6 11 (by decide)) (g 6 10 11 (by decide)) (g 3 6 9 (by decide)) (g 0 12 9 (by decide))
  exact absurd (ne01 _ h0 h1) h2

/-! ### Loops -/

/-- The winners that no single join rules out. -/
def dom (i : Fin 13) : List (Fin 3) :=
  ![[0, 1, 2], [0, 2], [0, 1], [1, 2], [0, 1], [0, 2], [1, 2], [0, 1, 2], [0, 1, 2], [0, 1, 2],
    [0], [1], [2]] i

abbrev Tri := Fin 13 × Fin 13 × Fin 13

def node (t : Tri) : Fin 3 → Fin 13 := ![t.1, t.2.1, t.2.2]

def scopes : List Tri := joins.map fun t => (t.1, t.2.1, t.2.2.1)

/-- Admissible winners for one join. -/
def Ok (t : Tri) (r : Fin 3 × Fin 3 × Fin 3) : Prop :=
  r.1 ∈ dom t.1 ∧ r.2.1 ∈ dom t.2.1 ∧ r.2.2 ∈ dom t.2.2 ∧ (t.1 = t.2.1 → r.1 = r.2.1) ∧
    (t.1 = t.2.2 → r.1 = r.2.2) ∧ (t.2.1 = t.2.2 → r.2.1 = r.2.2) ∧ Cons r.1 r.2.1 r.2.2

instance (t : Tri) (r : Fin 3 × Fin 3 × Fin 3) : Decidable (Ok t r) := by
  unfold Ok; infer_instance

def at3 (r : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3 := ![r.1, r.2.1, r.2.2]

/-- A winner that is not in `dom` is ruled out by a join whose other part and
    union have Condorcet winners. -/
theorem dom_excluded : ∀ i : Fin 10, ∀ s, s ∉ dom (i.castLE (by omega)) → ∃ t ∈ scopes,
    t.1 = i.castLE (by omega) ∧ 10 ≤ t.2.1.val ∧ 10 ≤ t.2.2.val ∧
      ¬ Cons s (val (fun _ => 0) t.2.1) (val (fun _ => 0) t.2.2) := by
  decide +kernel

/-- Each winner in `dom` at a member of a join extends to admissible winners
    for the whole join. -/
theorem dom_supported : ∀ t ∈ scopes, ∀ m, ∀ s ∈ dom (node t m), ∃ r, Ok t r ∧ at3 r m = s := by
  decide +kernel

/-- A step: a join, the place it is entered at, the place it is left at. -/
abbrev Link := Tri × Fin 3 × Fin 3

/-- The links form a chain from the profile u to the profile w. -/
def IsWalk : Fin 10 → List Link → Fin 10 → Prop
  | u, [], w => u = w
  | u, (t, m, k) :: l, w => t ∈ scopes ∧ node t m = u.castLE (by omega) ∧
      ∃ v : Fin 10, node t k = v.castLE (by omega) ∧ IsWalk v l w

/-- The chain can be given admissible winners from s to s'. -/
def Runs : Fin 3 → List Link → Fin 3 → Prop
  | s, [], s' => s = s'
  | s, (t, m, k) :: l, s' => ∃ r, Ok t r ∧ at3 r m = s ∧ Runs (at3 r k) l s'

/-- The winners reached from a set S by one step. -/
def img (t : Tri) (m k : Fin 3) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  Finset.univ.filter fun s' => ∃ r, Ok t r ∧ at3 r m ∈ S ∧ at3 r k = s'

def code (S : Finset (Fin 3)) : ℕ :=
  (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) + (if 2 ∈ S then 4 else 0)

/-- For each start, the sets of winners reached at each profile, as bits
    8·(profile) + (code of the set). -/
def reach : Fin 10 → Fin 3 → ℕ :=
  ![![606833478603184842223746, 606907121446708008591492, 682391199322218877690000],
    ![606833334470404580319936, 0, 606833334470404580323456],
    ![606833334470404580450432, 606833334470404580581536, 0],
    ![0, 606833334470404647428224, 606833334470404848754824],
    ![606833334470413170253952, 606833334470421760188576, 0],
    ![606833334472603603574976, 0, 606833334487996766363776],
    ![0, 606833335596304487161984, 606833338974004207689864],
    ![606833478585592656175232, 606833622700780732031168, 606834487391909187166400],
    ![606870227958551999422624, 606907121446699418525824, 607128482375583933145248],
    ![616278067436143870746760, 625722800401883161174152, 682391198196318903738496]]

def In (v : Fin 10) (s : Fin 3) (u : Fin 10) (S : Finset (Fin 3)) : Prop :=
  (reach v s).testBit (8 * u + code S) = true

instance (v s u S) : Decidable (In v s u S) := by unfold In; infer_instance

lemma reach_start : ∀ v : Fin 10, ∀ s ∈ dom (v.castLE (by omega)), In v s v {s} := by
  decide +kernel

lemma reach_end : ∀ v s S, s ∈ dom (Fin.castLE (by omega) v) → In v s v S → s ∈ S := by
  decide +kernel

lemma reach_step : ∀ t ∈ scopes, ∀ m k : Fin 3, ∀ u w : Fin 10, node t m = u.castLE (by omega) →
    node t k = w.castLE (by omega) → ∀ S : Finset (Fin 3), ∀ v s, In v s u S →
      In v s w (img t m k S) := by
  decide +kernel

lemma follow (v : Fin 10) (s : Fin 3) (w : Fin 10) : ∀ (l : List Link) (u : Fin 10)
    (S : Finset (Fin 3)), In v s u S → IsWalk u l w →
      ∃ S', In v s w S' ∧ ∀ s' ∈ S', ∃ s0 ∈ S, Runs s0 l s'
  | [], u, S, hS, hw => ⟨S, by cases hw; exact hS, fun s' h => ⟨s', h, rfl⟩⟩
  | (t, m, k) :: l, u, S, hS, ⟨ht, hm, x, hk, hw⟩ => by
      obtain ⟨S', h1, h2⟩ := follow v s w l x _ (reach_step t ht m k u x hm hk S v s hS) hw
      refine ⟨S', h1, fun s' hs' => ?_⟩
      obtain ⟨s1, hs1, hr⟩ := h2 s' hs'
      simp only [img, Finset.mem_filter, Finset.mem_univ, true_and] at hs1
      obtain ⟨r, ho, hmS, hks⟩ := hs1
      exact ⟨at3 r m, hmS, r, ho, rfl, hks ▸ hr⟩

/-- **No loop shows the obstruction.** Every closed walk, of any length, can
    be run from s back to s, for every winner s in `dom`. -/
theorem loops_return (v : Fin 10) (l : List Link) (hl : IsWalk v l v) :
    ∀ s ∈ dom (v.castLE (by omega)), Runs s l s := by
  intro s hs
  obtain ⟨S', h1, h2⟩ := follow v s v l v {s} (reach_start v s hs) hl
  obtain ⟨s0, h0, hr⟩ := h2 s (reach_end v s S' hs h1)
  rwa [Finset.mem_singleton.mp h0] at hr

/-- For two alternatives, consistency on a join is "not all equal", with the
    union's winner exchanged. -/
theorem two_values (a b c : Bool) : (a = b → c = a) ↔ ¬ (a = b ∧ b = !c) := by
  revert a b c; decide

end LoopsOfJoins
