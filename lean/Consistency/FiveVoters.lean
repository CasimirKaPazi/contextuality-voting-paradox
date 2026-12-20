/-
  *Consistency as an Extension Problem* (`notes/consistency/consistency-as-extension.md`), Section 3f: no deterministic
  rule from five voters, for every number of alternatives from four on.

  The proof is a case analysis that was found by a SAT solver and a search, and that the kernel checks. A case
  distinction asks which of the four alternatives is elected at an electorate of two or three voters. Every case ends
  with two electorates that elect the same alternative while their union elects another one.

  * `Cases`, `ok`: the case analysis as data, and the check that each of its steps is right. `table` lists the
    electorates and `wins` those with a Condorcet winner.
  * `sound`: the check is enough for any relation "the electorate s elects x" that satisfies the four conditions of
    `Elects`.
  * `det5`: **four alternatives, the encoding of `FourAlternatives.lean`: no rule on electorates of up to five voters
    elects the Condorcet winner and is consistent on joins.** `threshold_det`: up to four voters there is one, with
    participation.
  * `det5_many`: **the same for every finite or countable set of at least four alternatives.** Four alternatives are
    ranked above the others. At an electorate of two or three such voters none of the others can be elected (`no_new`):
    if z were, some further voters who elect z would give a union of five voters in which the first choice of one voter
    is the Condorcet winner.

  Not here: whether a deterministic rule exists up to four voters for five and more alternatives.
-/
module

public import Mathlib
public import Consistency.FourAlternativesRules
public import Consistency.ManyAlternatives

@[expose] public section

namespace FiveVoters

open FourAlternatives (rk Prof size)
open ManyAlternatives (cnt)

/-! ### The case analysis as data -/

/-- A case analysis. `l i j k`: the electorates i and j elect the same alternative, and their union k another one.
`j i j k t`: i and j elect the same alternative, so k does, and t goes on. `c k a b c d`: the four cases for k. -/
inductive Cases
  | l (i j k : ℕ)
  | j (i j k : ℕ) (t : Cases)
  | c (k : ℕ) (t0 t1 t2 t3 : Cases)

/-- The electorates, as lists of rankings in the order of `FourAlternatives.rk`. -/
def table : List (List (Fin 24)) :=
  [[12], [18], [6], [0], [0,0], [6,6], [18,18], [1,6,18], [0,4,12,13,22], [0,0,9,17,21], [4,6,6,13,22], [3],
  [12,12], [0,0,10,14,23], [0,6,12], [3,6,6,16,19], [0,12,18], [1], [7], [13], [3,6,14,18,18], [3,10,18], [8],
  [10,13,18], [10,10,14,18,23], [0,8,12,18,18], [1,3,16,18,19], [1,12,18], [4,7,12,12,20], [0,7,20], [1,16,19],
  [7,16,19], [7,9,17,20,21], [9], [4,9,20], [4,12,20], [4,4,13,20,22], [4,7,13,20,22], [9,16,17,19,21], [7,12,20],
  [6,10,14,14,23], [1,6,12], [8,9,12,17,21], [2], [0,13,22], [6,13,22], [10,13,14,22,23], [0,9,12,17,21],
  [3,9,17,19,21], [9,10,17,18,21], [2,4,7,14,20], [2,8,14], [2,3,14,16,19], [2,14,18], [1,10,14,18,23],
  [1,10,12,12,18], [21], [10,14,16,19,23], [3,4,16,19,20], [0,3,8,12,13], [0,8,10,12,18], [3,6,13], [3,13,18],
  [0,6,14], [1,3,6,6,14], [3,6,14,16,19], [6,14,18], [4], [1,3,10,18,19], [3,6,19], [3,12,19], [8,10,12,14,23],
  [10], [4,9,10,17,21], [4,10,12], [0,3,12,16,19], [3,13,16,19,22], [3,6,8,12,14], [0,3,6,12,14], [3,4,13,19,22],
  [1,17,21], [7,17,21], [4,13,17,21,22], [3,16,17,19,21], [0,9,21], [4,7,9,20,21], [1,3,6,14,21], [3,3,6,13,14],
  [14], [1,14,21], [1,10,14,21,23], [1,7,10,18,20], [9,12,21], [3,4,8,13,22], [3,8,10,14,23], [0,1,6,8,12],
  [0,8,12,17,21], [3,8,18], [22], [2,4,6,14,20], [2,9,22], [3,9,16,19,22], [2,6,14,16,19], [2,6,14,18,18],
  [3,3,13,16,19], [1,1,6,10,18], [4,13,16,19,22], [2,8,12], [1,4,10,17,18], [4,10,17], [4,10,14,17,23],
  [3,4,6,10,14], [17], [4,7,10,18,20], [3,4,7,19,20], [1,8,10,12,18], [0,10,23], [0,15,23], [6,15,23],
  [4,13,15,22,23], [0,14,21], [0,8,12,14,21], [1,10,14,18,21], [1,10,15,18,23], [10,13,23], [1,10,10,18,23],
  [1,9,10,18,21], [2,6,9,14,22], [10,14,17,21,23], [3,6,9,14,22], [3,4,10,16,19], [1,4,6,7,20], [1,4,7,18,20],
  [0,6,8,12,14], [11], [0,11,17], [4,7,11,17,20], [4,11,13,17,22], [0,11,15], [2,6,11,14,15], [0,8,11,12,15],
  [11,15,18], [19], [8,12,19], [0,12], [1,6], [1,18], [1,21], [2,14], [3,8], [3,13], [3,19], [4,10], [4,17], [4,20],
  [6,14], [7,20], [8,12], [9,21], [9,22], [10,18], [10,23], [11,15], [11,17], [13,22], [14,21], [15,23], [16,19],
  [17,21], [0,8,12], [1,10,18], [2,6,14], [3,6,14], [3,16,19], [4,7,20], [4,13,22], [9,17,21], [10,14,23],
  [0,3,8,12], [1,4,10,18], [1,10,18,21], [3,6,8,14], [4,7,10,20], [4,13,17,22], [9,11,17,21], [9,17,21,22],
  [10,14,21,23]]

/-- The electorates with a Condorcet winner, and the winner. -/
def wins : List (ℕ × Fin 4) :=
  [(0,2), (1,3), (2,1), (3,0), (4,0), (5,1), (6,3), (7,0), (8,2), (9,1), (10,0), (11,0), (12,2), (13,1), (14,0),
  (15,0), (16,0), (17,0), (18,1), (19,2), (20,0), (21,3), (22,1), (23,3), (24,1), (25,0), (26,3), (27,0), (28,0),
  (29,1), (30,3), (31,3), (32,3), (33,1), (34,3), (35,0), (36,0), (37,0), (38,2), (39,1), (40,2), (41,0), (42,1),
  (43,0), (44,2), (45,2), (46,3), (47,1), (48,2), (49,3), (50,1), (51,2), (52,0), (53,0), (54,1), (55,0), (56,3),
  (57,3), (58,3), (59,2), (60,0), (61,0), (62,0), (63,1), (64,1), (65,0), (66,1), (67,0), (68,3), (69,0), (70,0),
  (71,2), (72,1), (73,3), (74,0), (75,0), (76,2), (77,2), (78,0), (79,0), (80,3), (81,3), (82,3), (83,2), (84,1),
  (85,3), (86,1), (87,0), (88,2), (89,1), (90,1), (91,1), (92,1), (93,2), (94,2), (95,0), (96,1), (97,0), (98,3),
  (99,1), (100,2), (101,2), (102,0), (103,0), (104,0), (105,0), (106,3), (107,2), (108,3), (109,3), (110,3),
  (111,1), (112,2), (113,3), (114,0), (115,0), (116,1), (117,2), (118,2), (119,3), (120,1), (121,1), (122,1),
  (123,1), (124,3), (125,1), (126,1), (127,2), (128,3), (129,2), (130,3), (131,1), (132,0), (133,1), (134,1),
  (135,1), (136,3), (137,3), (138,1), (139,2), (140,1), (141,1), (142,3), (143,2)]

def el (k : ℕ) : List (Fin 24) := table.getD k []

/-- The value that is known for k. -/
def find (k : ℕ) : List (ℕ × Fin 4) → Option (Fin 4)
  | [] => none
  | a :: e => if a.1 = k then some a.2 else find k e

/-- k is the union of i and j, and has at most five voters. -/
def union (i j k : ℕ) : Bool :=
  0 < (el i).length && (0 < (el j).length && ((el k).length ≤ 5 && (el k).isPerm (el i ++ el j)))

/-- The check of a case analysis, with the values known so far. -/
def ok : Cases → List (ℕ × Fin 4) → Bool
  | .l i j k, e => union i j k && match find i e, find j e, find k e with
    | some x, some y, some z => x == y && !(z == x)
    | _, _, _ => false
  | .j i j k t, e => union i j k && match find i e, find j e with
    | some x, some y => x == y && ok t ((k, x) :: e)
    | _, _ => false
  | .c k t0 t1 t2 t3, e => (2 ≤ (el k).length && (el k).length ≤ 3) &&
      (ok t0 ((k, 0) :: e) && (ok t1 ((k, 1) :: e) && (ok t2 ((k, 2) :: e) && ok t3 ((k, 3) :: e))))

/-- x beats every other alternative in s. -/
def beats (s : List (Fin 24)) (x : Fin 4) : Prop := ∀ y, y ≠ x → cnt s y x < cnt s x y

instance (s : List (Fin 24)) (x : Fin 4) : Decidable (beats s x) := by unfold beats; infer_instance

lemma wins_ok : ∀ a ∈ wins, (el a.1).length ≤ 5 ∧ beats (el a.1) a.2 := by decide +kernel

open Cases in
set_option maxRecDepth 20000 in
/-- The case analysis, with 109 distinctions. -/
def tree : Cases :=
  c 157 (l 157 43 107) (c 170 (j 170 67 179 (c 151 (l 151 170 68) (l 151 2 69) (l 151 0 70) (c 177 (l 177 4 13) (l
  177 157 71) (c 164 (l 164 3 44) (l 164 2 45) (l 164 177 46) (c 153 (l 153 170 108) (l 153 72 109) (l 153 177 110)
  (j 153 164 183 (c 175 (c 144 (l 144 175 8) (l 144 2 14) (c 172 (c 173 (c 146 (l 146 173 26) (l 146 2 7) (l 146 0
  27) (c 152 (l 152 172 111) (c 176 (l 176 4 9) (l 176 152 73) (l 176 144 47) (l 176 151 48)) (l 152 0 74) (l 152
  146 179))) (l 173 5 15) (l 173 144 75) (l 173 164 76)) (l 172 157 77) (l 172 144 78) (l 172 6 20)) (l 144 1 16))
  (l 175 5 10) (l 175 112 183) (l 175 151 79))))) (c 160 (l 160 11 21) (c 174 (c 146 (c 176 (l 176 4 9) (l 176 160
  49) (c 144 (c 175 (l 175 144 8) (l 175 5 10) (c 168 (l 168 17 80) (l 168 18 81) (l 168 175 82) (c 173 (l 173 146
  26) (l 173 5 15) (c 148 (l 148 174 50) (l 148 22 51) (l 148 173 52) (l 148 1 53)) (l 173 168 83))) (l 175 151 79))
  (l 144 2 14) (l 144 176 47) (l 144 1 16)) (l 176 151 48)) (l 146 2 7) (l 146 0 27) (l 146 177 54)) (l 174 160 113)
  (l 174 12 28) (l 174 151 114)) (l 160 19 23) (l 160 177 24))))) (l 170 157 115) (l 170 12 55) (j 170 56 180 (c 158
  (l 158 3 84) (c 156 (l 156 3 29) (c 161 (l 161 3 116) (c 166 (l 166 3 117) (l 166 2 118) (c 177 (l 177 4 13) (l
  177 157 71) (c 167 (l 167 17 30) (l 167 18 31) (l 167 177 57) (c 176 (l 176 4 9) (l 176 156 32) (c 144 (c 164 (l
  164 3 44) (l 164 2 45) (l 164 177 46) (c 174 (c 175 (l 175 144 8) (l 175 5 10) (l 175 166 119) (c 154 (c 173 (l
  173 154 58) (l 173 5 15) (c 148 (l 148 174 50) (l 148 22 51) (l 148 173 52) (l 148 1 53)) (l 173 164 76)) (l 154
  33 34) (l 154 0 35) (l 154 175 36))) (l 174 158 85) (l 174 12 28) (l 174 164 37))) (l 144 2 14) (l 144 176 47) (l
  144 1 16)) (l 176 167 38))) (j 177 56 186 (c 165 (l 165 3 120) (l 165 161 186) (c 160 (l 160 11 21) (c 147 (c 172
  (l 172 147 86) (l 172 157 77) (c 150 (c 169 (l 169 150 59) (l 169 160 60) (l 169 165 121) (l 169 6 25)) (l 150 2
  61) (l 150 172 87) (l 150 1 62)) (l 172 6 20)) (l 147 160 180) (l 147 88 89) (l 147 177 90)) (l 160 19 23) (l 160
  177 24)) (l 165 170 122)))) (l 166 170 123)) (l 161 19 124) (l 161 170 125)) (l 156 0 39) (l 156 170 91)) (l 158 0
  92) (l 158 170 126)))) (c 168 (l 168 17 80) (l 168 18 81) (c 177 (l 177 4 13) (c 155 (l 155 3 63) (l 155 177 40)
  (c 175 (c 144 (l 144 175 8) (l 144 2 14) (c 149 (l 149 175 93) (l 149 177 94) (j 149 155 181 (j 149 144 178 (c 172
  (c 145 (l 145 172 64) (c 169 (l 169 11 178) (l 169 145 95) (l 169 168 96) (l 169 6 25)) (l 145 0 41) (l 145 1 7))
  (l 172 22 181) (l 172 144 78) (l 172 6 20)))) (l 149 1 97)) (l 144 1 16)) (l 175 5 10) (l 175 168 82) (c 156 (l
  156 3 29) (c 154 (c 173 (l 173 154 58) (l 173 5 15) (l 173 155 65) (c 176 (l 176 4 9) (l 176 156 32) (l 176 157
  42) (j 176 98 185 (c 167 (l 167 17 30) (l 167 18 31) (c 171 (l 171 154 99) (c 159 (l 159 43 100) (l 159 171 127)
  (l 159 168 185) (l 159 173 101)) (l 171 167 102) (l 171 6 103)) (l 167 176 38))))) (l 154 33 34) (l 154 0 35) (l
  154 175 36)) (l 156 0 39) (l 156 175 37))) (l 155 1 66)) (l 177 168 128) (c 160 (l 160 11 21) (c 169 (c 150 (l 150
  169 59) (l 150 2 61) (c 146 (c 173 (l 173 146 26) (l 173 5 15) (l 173 150 104) (c 176 (l 176 4 9) (l 176 160 49)
  (l 176 157 42) (j 176 98 185 (c 151 (c 159 (l 159 43 100) (c 172 (c 145 (l 145 172 64) (c 170 (l 170 151 68) (l
  170 145 105) (l 170 12 55) (j 170 56 180 (c 147 (l 147 172 86) (l 147 160 180) (l 147 88 89) (l 147 177 90)))) (l
  145 0 41) (l 145 1 7)) (l 172 159 129) (l 172 150 87) (l 172 6 20)) (l 159 168 185) (l 159 173 101)) (l 151 2 69)
  (l 151 0 70) (l 151 176 48))))) (l 146 2 7) (l 146 0 27) (l 146 177 54)) (l 150 1 62)) (l 169 160 60) (l 169 168
  96) (l 169 6 25)) (l 160 19 23) (l 160 177 24))) (c 173 (c 154 (l 154 173 58) (l 154 33 34) (l 154 0 35) (c 146 (l
  146 173 26) (l 146 2 7) (l 146 0 27) (c 176 (l 176 4 9) (c 152 (l 152 173 130) (l 152 176 73) (l 152 0 74) (j 152
  146 179 (c 156 (l 156 3 29) (l 156 176 32) (l 156 0 39) (j 156 152 182 (c 170 (l 170 67 179) (c 174 (c 145 (l 145
  174 131) (l 145 170 105) (l 145 0 41) (l 145 1 7)) (l 174 72 182) (l 174 12 28) (l 174 146 132)) (l 170 12 55) (l
  170 156 91)))))) (l 176 157 42) (c 167 (l 167 17 30) (l 167 18 31) (c 175 (c 144 (l 144 175 8) (l 144 2 14) (c 177
  (l 177 4 13) (c 149 (l 149 175 93) (l 149 177 94) (j 149 144 178 (c 155 (l 155 3 63) (l 155 177 40) (j 155 149 181
  (c 172 (c 145 (l 145 172 64) (c 169 (l 169 11 178) (l 169 145 95) (l 169 155 133) (l 169 6 25)) (l 145 0 41) (l
  145 1 7)) (l 172 22 181) (l 172 167 65) (l 172 6 20))) (l 155 1 66))) (l 149 1 97)) (l 177 167 57) (l 177 146 54))
  (l 144 1 16)) (l 175 5 10) (l 175 167 106) (l 175 154 36)) (l 167 176 38))))) (l 173 5 15) (c 144 (c 150 (c 155 (l
  155 3 63) (c 148 (c 176 (l 176 4 9) (j 176 134 184 (c 160 (l 160 11 21) (l 160 176 49) (l 160 19 23) (c 156 (l 156
  3 29) (l 156 176 32) (l 156 0 39) (c 175 (l 175 144 8) (l 175 5 10) (c 177 (l 177 4 13) (l 177 155 40) (c 164 (l
  164 3 44) (l 164 2 45) (l 164 177 46) (c 174 (l 174 148 50) (c 158 (l 158 3 84) (l 158 174 85) (l 158 0 92) (c 163
  (l 163 3 135) (l 163 174 136) (l 163 175 137) (l 163 158 184))) (l 174 12 28) (l 174 164 37))) (l 177 160 24)) (l
  175 156 37))))) (l 176 157 42) (c 167 (l 167 17 30) (l 167 18 31) (c 175 (l 175 144 8) (l 175 5 10) (l 175 167
  106) (c 154 (c 171 (l 171 154 99) (c 162 (l 162 3 138) (l 162 171 139) (c 169 (l 169 150 59) (c 160 (l 160 11 21)
  (l 160 169 60) (l 160 19 23) (c 177 (l 177 4 13) (l 177 155 40) (l 177 167 57) (l 177 160 24))) (l 169 162 140) (l
  169 6 25)) (l 162 1 141)) (l 171 167 102) (l 171 6 103)) (l 154 33 34) (l 154 0 35) (l 154 175 36))) (l 167 176
  38))) (l 148 22 51) (l 148 173 52) (l 148 1 53)) (l 155 173 65) (l 155 1 66)) (l 150 2 61) (l 150 173 104) (l 150
  1 62)) (l 144 2 14) (l 144 173 75) (l 144 1 16)) (l 173 168 83))) (l 157 142 143)

lemma tree_ok : ok tree wins = true := by decide +kernel

/-! ### The check is enough -/

/-- What is used of a rule: `R s x` says that the electorate s elects x. -/
structure Elects (R : List (Fin 24) → Fin 4 → Prop) : Prop where
  one : ∀ s x y, R s x → R s y → x = y
  some : ∀ s, 2 ≤ s.length → s.length ≤ 3 → ∃ x, R s x
  win : ∀ s x, s.length ≤ 5 → beats s x → R s x
  join : ∀ s t u x, 0 < s.length → 0 < t.length → u.length ≤ 5 → u.Perm (s ++ t) → R s x → R t x → R u x

variable {R : List (Fin 24) → Fin 4 → Prop}

lemma find_mem {k : ℕ} {x : Fin 4} : ∀ {e : List (ℕ × Fin 4)}, find k e = some x → (k, x) ∈ e
  | [], h => by simp [find] at h
  | a :: e, h => by
    unfold find at h
    split_ifs at h with c
    · obtain ⟨a1, a2⟩ := a
      obtain rfl : a1 = k := c
      obtain rfl : a2 = x := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (find_mem h)

lemma union_spec (h : Elects R) {i j k : ℕ} (hu : union i j k = true) {x : Fin 4} (hi : R (el i) x) (hj : R (el j) x) :
    R (el k) x := by
  simp only [union, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨a, b, c, d⟩ := hu
  exact h.join _ _ _ x a b c (List.isPerm_iff.1 d) hi hj

theorem sound (h : Elects R) : ∀ (t : Cases) (e : List (ℕ × Fin 4)), (∀ a ∈ e, R (el a.1) a.2) → ok t e = true → False
  | .l i j k, e, he, ht => by
    rw [ok, Bool.and_eq_true] at ht
    obtain ⟨hu, ht⟩ := ht
    split at ht
    · rename_i x y z hx hy hz
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ht
      obtain ⟨rfl, hne⟩ := ht
      exact hne (h.one _ _ _ (he _ (find_mem hz)) (union_spec h hu (he _ (find_mem hx)) (he _ (find_mem hy))))
    · exact Bool.false_ne_true ht
  | .j i j k t, e, he, ht => by
    rw [ok, Bool.and_eq_true] at ht
    obtain ⟨hu, ht⟩ := ht
    split at ht
    · rename_i x y hx hy
      rw [Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨rfl, ht⟩ := ht
      refine sound h t _ (List.forall_mem_cons.2 ⟨?_, he⟩) ht
      exact union_spec h hu (he _ (find_mem hx)) (he _ (find_mem hy))
    · exact Bool.false_ne_true ht
  | .c k t0 t1 t2 t3, e, he, ht => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨l1, l2⟩, h0, h1, h2, h3⟩ := ht
    obtain ⟨x, hx⟩ := h.some _ l1 l2
    have c : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by clear hx; revert x; decide
    rcases c with rfl | rfl | rfl | rfl
    · exact sound h t0 _ (List.forall_mem_cons.2 ⟨hx, he⟩) h0
    · exact sound h t1 _ (List.forall_mem_cons.2 ⟨hx, he⟩) h1
    · exact sound h t2 _ (List.forall_mem_cons.2 ⟨hx, he⟩) h2
    · exact sound h t3 _ (List.forall_mem_cons.2 ⟨hx, he⟩) h3

/-- No rule satisfies the four conditions. -/
theorem no_elects (h : Elects R) : False :=
  sound h tree wins (fun a ha => h.win _ _ (wins_ok a ha).1 (wins_ok a ha).2) tree_ok

/-! ### Four alternatives -/

/-- The anonymous profile of a list of rankings. -/
def prof (s : List (Fin 24)) : Prof := fun i => s.count i

lemma prof_cons (i : Fin 24) (s : List (Fin 24)) : prof (i :: s) = prof s + FourAlternatives.voter i := by
  funext j
  by_cases h : i = j
  · subst h; simp [prof, FourAlternatives.voter]
  · simp [prof, FourAlternatives.voter, h, Ne.symm h]

lemma prof_append (s t : List (Fin 24)) : prof (s ++ t) = prof s + prof t := by
  funext j; simp [prof]

lemma prof_perm {s t : List (Fin 24)} (h : s.Perm t) : prof s = prof t := funext fun _ => h.count_eq _

lemma size_nil : size (prof []) = 0 := by decide +kernel

lemma pref_nil : ∀ x y, FourAlternatives.pref (prof []) x y = 0 := by decide +kernel

lemma size_prof (s : List (Fin 24)) : size (prof s) = s.length := by
  induction s with
  | nil => exact size_nil
  | cons i s ih => rw [prof_cons, FourAlternatives.size_add, ih, FourAlternatives.size_voter, List.length_cons]

lemma pref_prof (s : List (Fin 24)) (x y : Fin 4) : FourAlternatives.pref (prof s) x y = cnt s x y := by
  induction s with
  | nil => exact pref_nil x y
  | cons i s ih => rw [prof_cons, FourAlternatives.pref_add, ih, FourAlternatives.pref_voter, cnt, cnt, List.countP_cons]; simp

/-- **Four alternatives, five voters**: no rule elects the Condorcet winner and is consistent on joins. -/
theorem det5 : ¬ ∃ W : Prof → Fin 4, (∀ p x, size p ≤ 5 → FourAlternatives.CW p x → W p = x) ∧
    ∀ p q, 0 < size p → 0 < size q → size (p + q) ≤ 5 → W p = W q → W (p + q) = W p := by
  rintro ⟨W, hC, hJ⟩
  refine no_elects (R := fun s x => W (prof s) = x) ⟨fun s x y a b => a.symm.trans b, fun s _ _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro s x hs hx
    refine hC _ _ (by rwa [size_prof]) fun y hy => ?_
    rw [pref_prof, pref_prof]
    exact hx y hy
  · intro s t u x hs ht hu hp a b
    have e : prof u = prof s + prof t := by rw [prof_perm hp, prof_append]
    rw [e, hJ _ _ (by rwa [size_prof]) (by rwa [size_prof]) (by rwa [← e, size_prof]) (a.trans b.symm), a]

/-- **The threshold for deterministic rules, four alternatives**: up to four voters there is a rule that elects the
Condorcet winner, is consistent on joins and satisfies participation, and up to five there is none with the first two. -/
theorem threshold_det :
    (∃ W : Prof → Fin 4, (∀ p x, size p ≤ 4 → FourAlternatives.CW p x → W p = x) ∧
      (∀ p q, 0 < size p → 0 < size q → size (p + q) ≤ 4 → W p = W q → W (p + q) = W p) ∧
      ∀ p i, size p + 1 ≤ 4 → rk i (W (p + FourAlternatives.voter i)) ≤ rk i (W p)) ∧
    ¬ ∃ W : Prof → Fin 4, (∀ p x, size p ≤ 5 → FourAlternatives.CW p x → W p = x) ∧
      ∀ p q, 0 < size p → 0 < size q → size (p + q) ≤ 5 → W p = W q → W (p + q) = W p :=
  ⟨FourAlternatives.exists_det, det5⟩

/-! ### Every number of alternatives from four on -/

open GibbardMany (Rank)
open ManyAlternatives (CW pref lev pref_add pref_el pref_old card_el lev_old lev_new lev_top lev_inj old_new none_ne)

variable {α : Type*} {e : Fin 4 ↪ α} {n : α → ℕ} (hn : Function.Injective n)

lemma top_exists : ∀ i, ∃ k, rk i k = 0 := by decide

/-- Voters who all rank x above y. -/
lemma pref_mem {t : Option α} (ht : ∀ k, t ≠ some (e k)) (s : List (Fin 24)) {x y : α}
    (h : ∀ i ∈ s, lev e n t i x < lev e n t i y) : pref (ManyAlternatives.el e n hn ht s) x y = s.length ∧
      pref (ManyAlternatives.el e n hn ht s) y x = 0 := by
  rw [pref_el, pref_el]
  exact ⟨List.countP_eq_length.2 fun i hi => by simpa using h i hi,
    List.countP_eq_zero.2 fun i hi => by simpa using (h i hi).le⟩

lemma cnt_le (s : List (Fin 24)) (x y : Fin 4) : cnt s x y + cnt s y x ≤ s.length := by
  induction s with
  | nil => simp [cnt]
  | cons i s ih =>
    simp only [cnt, List.countP_cons, List.length_cons, decide_eq_true_eq] at ih ⊢
    split_ifs <;> omega

lemma el_append {t : Option α} (ht : ∀ k, t ≠ some (e k)) (s u : List (Fin 24)) :
    ManyAlternatives.el e n hn ht (s ++ u) = ManyAlternatives.el e n hn ht s + ManyAlternatives.el e n hn ht u := by
  simp [ManyAlternatives.el]

lemma el_perm {t : Option α} (ht : ∀ k, t ≠ some (e k)) {s u : List (Fin 24)} (h : s.Perm u) :
    ManyAlternatives.el e n hn ht s = ManyAlternatives.el e n hn ht u :=
  Multiset.coe_eq_coe.2 (h.map _)

/-- A winner among the four is the Condorcet winner among all. -/
lemma cw_el {s : List (Fin 24)} (hs : 0 < s.length) {x : Fin 4} (h : beats s x) :
    CW (ManyAlternatives.el e n hn none_ne s) (e x) := by
  intro y hy
  by_cases c : ∃ l, e l = y
  · obtain ⟨l, rfl⟩ := c
    rw [pref_old, pref_old]
    exact h l fun h => hy (by rw [h])
  · obtain ⟨a, b⟩ := pref_mem hn none_ne s fun i _ => old_new (n := n) none_ne (by simpa using c) (by simp) x i
    rw [a, b]
    exact hs

/-- At two or three voters none of the added alternatives is elected. -/
lemma no_new {W : Multiset (Rank α) → α} (hC : ∀ p x, Multiset.card p ≤ 5 → CW p x → W p = x)
    (hJ : ∀ p q, 0 < Multiset.card p → 0 < Multiset.card q → Multiset.card (p + q) ≤ 5 → W p = W q → W (p + q) = W p)
    {s : List (Fin 24)} (h2 : 2 ≤ s.length) (h3 : s.length ≤ 3) : ∃ x, W (ManyAlternatives.el e n hn none_ne s) = e x := by
  by_contra hno
  set p := ManyAlternatives.el e n hn none_ne s with hp
  obtain ⟨z, hz⟩ : ∃ z, W p = z := ⟨_, rfl⟩
  have hz' : ∀ k, e k ≠ z := fun k h => hno ⟨k, hz.trans h.symm⟩
  have ht : ∀ k, (some z : Option α) ≠ some (e k) := fun k h => hz' k (Option.some.inj h).symm
  obtain ⟨i, s', rfl⟩ : ∃ i s', s = i :: s' := by
    cases s with
    | nil => simp at h2
    | cons i s' => exact ⟨i, s', rfl⟩
  obtain ⟨k, hk⟩ := top_exists i
  set r : List (Fin 24) := List.replicate (3 - (i :: s').length) i with hr
  have lr : r.length = 3 - (i :: s').length := by simp [hr]
  have mr : ∀ j ∈ r, j = i := fun j hj => List.eq_of_mem_replicate hj
  set q1 := ManyAlternatives.el e n hn ht [i, i] with hq1
  set q2 := ManyAlternatives.el e n hn none_ne r with hq2
  have c0 : Multiset.card p = (i :: s').length := card_el hn none_ne _
  have c1 : Multiset.card q1 = 2 := card_el hn ht _
  have c2 : Multiset.card q2 = r.length := card_el hn none_ne _
  have le : ∀ u : List (Fin 24), ∀ x y, pref (ManyAlternatives.el e n hn none_ne u) x y ≤ u.length := fun u x y => by
    rw [pref_el]; exact List.countP_le_length
  -- z is first for two voters of at most three
  have w1 : CW (q1 + q2) z := by
    intro y hy
    obtain ⟨a, b⟩ := pref_mem hn ht [i, i] (x := z) (y := y) fun j _ => by
      have := (lev_inj e n hn ht j).ne hy
      rw [lev_top] at this ⊢
      omega
    have := le r y z
    rw [← hq2] at this
    rw [pref_add, pref_add, a, b, List.length_cons, List.length_cons, List.length_nil]
    omega
  -- the first choice of the voter i wins the union
  have w2 : CW (p + (q1 + q2)) (e k) := by
    intro y hy
    rw [pref_add, pref_add, pref_add, pref_add]
    by_cases hyz : y = z
    · subst hyz
      obtain ⟨a, b⟩ := pref_mem hn none_ne (i :: s') fun j _ => old_new (n := n) none_ne hz' (by simp) k j
      obtain ⟨a', b'⟩ := pref_mem hn none_ne r fun j _ => old_new (n := n) none_ne hz' (by simp) k j
      have u : pref q1 y (e k) ≤ 2 := by rw [hq1, pref_el]; exact List.countP_le_length
      rw [a, b, a', b']
      omega
    have first : ∀ {t : Option α} (_ : ∀ k, t ≠ some (e k)), t ≠ some y → lev e n t i (e k) < lev e n t i y := by
      intro t h hty
      by_cases c : ∃ l, e l = y
      · obtain ⟨l, rfl⟩ := c
        have : rk i l ≠ rk i k := (ManyAlternatives.rk_inj i).ne fun h => hy (by rw [h])
        rw [lev_old e n h, lev_old e n h]
        omega
      · exact old_new h (by simpa using c) hty k i
    obtain ⟨a, b⟩ := pref_mem hn ht [i, i] (x := e k) (y := y) fun j hj => by
      obtain rfl : j = i := by simpa using hj
      exact first ht (by simpa using Ne.symm hyz)
    obtain ⟨a', b'⟩ := pref_mem hn none_ne r (x := e k) (y := y) fun j hj => by
      obtain rfl := mr j hj
      exact first none_ne (by simp)
    have u : 1 ≤ pref p (e k) y ∧ pref p (e k) y + pref p y (e k) ≤ (i :: s').length := by
      by_cases c : ∃ l, e l = y
      · obtain ⟨l, rfl⟩ := c
        have : rk i l ≠ rk i k := (ManyAlternatives.rk_inj i).ne fun h => hy (by rw [h])
        rw [hp, pref_old, pref_old]
        refine ⟨?_, cnt_le _ _ _⟩
        exact List.countP_pos_iff.2 ⟨i, List.mem_cons_self, by simp; omega⟩
      · obtain ⟨a, b⟩ := pref_mem hn none_ne (i :: s') fun j _ =>
          old_new (n := n) none_ne (by simpa using c) (by simp) k j
        rw [hp, a, b]
        omega
    rw [a, b, a', b', List.length_cons, List.length_cons, List.length_nil]
    omega
  have cq : Multiset.card (q1 + q2) = 2 + r.length := by rw [Multiset.card_add, c1, c2]
  have cs : Multiset.card (p + (q1 + q2)) = 5 := by rw [Multiset.card_add, cq, c0]; omega
  have e1 := hC _ _ (by omega) w1
  have e2 := hC _ _ cs.le w2
  have e3 := hJ p (q1 + q2) (by omega) (by omega) cs.le (hz.trans e1.symm)
  exact hz' k (by rw [← e2, e3, hz])

/-- **Five voters, every number of alternatives from four on**: no rule elects the Condorcet winner and is consistent on
joins. -/
theorem det5_many [Countable α] (f : Fin 4 ↪ α) :
    ¬ ∃ W : Multiset (Rank α) → α, (∀ p x, Multiset.card p ≤ 5 → CW p x → W p = x) ∧
      ∀ p q, 0 < Multiset.card p → 0 < Multiset.card q → Multiset.card (p + q) ≤ 5 → W p = W q → W (p + q) = W p := by
  rintro ⟨W, hC, hJ⟩
  obtain ⟨n, hn⟩ := exists_injective_nat α
  refine no_elects (R := fun s x => W (ManyAlternatives.el f n hn none_ne s) = f x)
    ⟨fun s x y a b => f.injective (a.symm.trans b), fun s h2 h3 => no_new hn hC hJ h2 h3, ?_, ?_⟩
  · intro s x hs hx
    rcases Nat.eq_zero_or_pos s.length with h0 | h0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      exact absurd (hx (x + 1) (by revert x; decide)) (by simp [cnt])
    · exact hC _ _ ((card_el hn none_ne s).trans_le hs) (cw_el hn h0 hx)
  · intro s t u x hs ht hu hp a b
    have e := (el_perm hn (e := f) none_ne hp).trans (el_append hn none_ne s t)
    rw [e, hJ _ _ (by rwa [card_el]) (by rwa [card_el]) (by rw [← e, card_el]; exact hu) (a.trans b.symm), a]

end FiveVoters
