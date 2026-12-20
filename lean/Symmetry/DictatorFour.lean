/-
  Four alternatives: every local unanimous rule of two voters is a dictatorship, the case that *Equivariant
  Obstructions* (`notes/symmetry/equivariant-obstructions.md`) computes in Section 6.5. With `TwoVoters.lean` it gives
  Proposition 14 without a hypothesis.

  The sets of rankings are written as in `StepsFour.lean`, now one for each pair of rankings. Let t be the ranking
  with the two middle places of 1 exchanged. F(1, t) is within one step of 1 and of t, so it is 1 or t. Starting with
  F(1, t) = 1 and with unanimity, thirteen rounds of the locality conditions leave each F(a, b) one value, the ballot
  of voter 1 (`first`), which the kernel checks in three parts. The case F(1, t) = t becomes this one when the voters
  are exchanged and the alternatives renamed by t.
-/
module

public import Mathlib
public import Symmetry.StepsFour
public import Symmetry.TwoVoters

@[expose] public section

open Finset

namespace Permutohedron

namespace Four

abbrev Table := List (List ℕ)

def get (D : Table) (a b : Fin 24) : ℕ := (D.getD a []).getD b 0

def mk (f : Fin 24 → Fin 24 → ℕ) : Table := (List.finRange 24).map fun a => (List.finRange 24).map (f a)

lemma get_mk (f : Fin 24 → Fin 24 → ℕ) (a b : Fin 24) : get (mk f) a b = f a b := by
  unfold get mk
  simp [List.getD_eq_getElem?_getD]

def full : ℕ := 16777215

lemma full_spec : ∀ v : Fin 24, full.testBit v = true := by decide +kernel

def grow' (m : ℕ) : ℕ := if m == full then full else grow m

lemma grow'_spec {m : ℕ} {i j : Fin 24} (hm : m.testBit i = true) (hj : (ball i).testBit j = true) :
    (grow' m).testBit j = true := by
  unfold grow'
  split_ifs
  · exact full_spec j
  · exact growTo_spec hm hj 24 i.2

def round₂ (G D : Table) : Table := mk fun a b =>
  (nbrs.getD a []).foldl (fun m x => m &&& get G x b) ((nbrs.getD b []).foldl (fun m x => m &&& get G a x) (get D a b))

def next (D : Table) : Table := round₂ (D.map fun r => r.map grow') D

lemma fold_spec {v : ℕ} {g : Fin 24 → ℕ} : ∀ (nb : List (Fin 24)) (m : ℕ), m.testBit v = true →
    (∀ x ∈ nb, (g x).testBit v = true) → (nb.foldl (fun m x => m &&& g x) m).testBit v = true := by
  intro nb
  induction nb with
  | nil => exact fun m h _ => h
  | cons a nb ih =>
    intro m h hG
    refine ih _ ?_ fun j hj => hG j (List.mem_cons_of_mem _ hj)
    rw [Nat.testBit_and, h, hG a List.mem_cons_self]; rfl

def Holds₂ (f : Fin 24 → Fin 24 → Fin 24) (D : Table) : Prop := ∀ a b, (get D a b).testBit (f a b) = true

lemma get_map (D : Table) (a b : Fin 24) : get (D.map fun r => r.map grow') a b = grow' (get D a b) := by
  have h0 : grow' 0 = 0 := by decide +kernel
  unfold get
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases D[(a : ℕ)]? with
  | none => simp [h0]
  | some r =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases r[(b : ℕ)]? <;> simp [h0]

lemma next_sound {f : Fin 24 → Fin 24 → Fin 24}
    (h1 : ∀ a a' b, dist (tab a) (tab a') ≤ 1 → dist (tab (f a b)) (tab (f a' b)) ≤ 1)
    (h2 : ∀ a b b', dist (tab b) (tab b') ≤ 1 → dist (tab (f a b)) (tab (f a b')) ≤ 1)
    {D : Table} (h : Holds₂ f D) : Holds₂ f (next D) := by
  intro a b
  rw [next, round₂, get_mk]
  refine fold_spec _ _ (fold_spec _ _ (h a b) fun x hx => ?_) fun x hx => ?_
  · rw [get_map]
    exact grow'_spec (h a x) (ball_spec _ _ (h2 a x b (by rw [dist_symm]; exact nbrs_spec b x hx)))
  · rw [get_map]
    exact grow'_spec (h x b) (ball_spec _ _ (h1 x a b (by rw [dist_symm]; exact nbrs_spec a x hx)))

/-- What is known at the start, if F(1, t) = 1. -/
def start₂ : Table := mk fun a b => if a = b then 2 ^ (a : ℕ) else if a = 0 ∧ b = 2 then 1 else full

/-- The sets after five rounds. -/
def five : Table :=
  [[1, 3, 1, 3, 5, 1, 65, 195, 5, 139, 277, 7, 65, 8387, 1, 41611, 17717, 285, 4289, 798913, 69, 2662595, 4373,
    8388607],
   [3, 2, 7, 10, 2, 2, 195, 130, 343, 522, 1079, 10, 4291, 8322, 71, 32770, 68926, 2272830, 798914, 565442, 4291,
    2138762, 8388607, 11053610],
   [5, 7, 4, 4, 20, 4, 69, 199, 260, 575, 1300, 20, 4, 291567, 4, 35567, 66836, 199732, 282949, 1855687, 260,
    16777215, 5326084, 12780820],
   [11, 10, 12, 8, 56, 8, 203, 138, 319, 520, 3132, 2600, 569823, 8200, 479, 33288, 199736, 133672, 2924747, 565898,
    8388607, 2140680, 12782120, 10652168],
   [21, 18, 20, 56, 16, 16, 343, 191, 1300, 2616, 1040, 2096, 20821, 11003, 276, 8620731, 66576, 131088, 1332500,
    16777215, 5326096, 14879288, 4392208, 8588336],
   [33, 42, 52, 40, 48, 32, 127, 683, 1332, 2600, 1072, 2080, 5623, 41642, 4408695, 35368, 65568, 133152, 16777215,
    2665000, 13829428, 10652192, 4394032, 8587808],
   [65, 195, 69, 203, 343, 71, 64, 192, 64, 41674, 17733, 203, 4160, 8384, 64, 565442, 1135956, 8388607, 266304,
    524352, 4160, 2896064, 8156484, 12382272],
   [195, 130, 199, 138, 191, 139, 192, 128, 20933, 640, 1495, 43658, 4288, 8320, 4289, 41088, 8388607, 2796200,
    262272, 532608, 1847488, 2662528, 8188032, 12368520],
   [261, 343, 260, 319, 1300, 276, 320, 20933, 256, 3900, 1280, 199984, 20736, 1339843, 256, 16777215, 66816,
    4392208, 1331456, 14504385, 1065216, 16208128, 4194560, 13714688],
   [683, 522, 575, 520, 2616, 2600, 41674, 640, 3900, 512, 134704, 2560, 2667203, 41472, 8388607, 33280, 8587808,
    133632, 15639234, 2662912, 16491008, 2130432, 14846464, 8389120],
   [1301, 1087, 1300, 3132, 1040, 1072, 21829, 1495, 1280, 200240, 1024, 3072, 1070340, 16777215, 17664, 12815912,
    66560, 197632, 5588224, 14636032, 1049600, 16207392, 4260864, 12780544],
   [2111, 2602, 3132, 2600, 2096, 2080, 2795, 43658, 199984, 2560, 3072, 2048, 16777215, 2140680, 12799252, 35328,
    198656, 133120, 15706112, 11176448, 16485648, 2099200, 12781568, 8521728],
   [4161, 4291, 4100, 569823, 20821, 4567, 4160, 4288, 20736, 2667203, 1070340, 8388607, 4096, 12288, 4096, 831680,
    5330176, 14110720, 266240, 790528, 1331200, 3944448, 5525504, 16519168],
   [8387, 8322, 291567, 8200, 11003, 41642, 8384, 8320, 1339843, 41472, 8388607, 2140680, 12288, 8192, 815296,
    40960, 15441920, 10660352, 794624, 532480, 3944448, 2662400, 16523264, 11051008],
   [16385, 20807, 16644, 17887, 17684, 4408695, 20544, 282817, 16640, 16777215, 17664, 12799252, 20480, 815296,
    16384, 3993600, 81920, 5457152, 1331200, 1855488, 1064960, 16531456, 5259264, 13975552],
   [41611, 32770, 35567, 33288, 166587, 35368, 565442, 41088, 8388607, 33280, 12815912, 35328, 831680, 40960,
    3993600, 32768, 10717696, 163840, 2924544, 2662400, 16547840, 2129920, 15368192, 10518528],
   [1137981, 69438, 66836, 199736, 66576, 65568, 1398100, 16777215, 66816, 8587808, 66560, 198656, 5330176,
    15441920, 81920, 10717696, 65536, 196608, 13975552, 16580608, 5308416, 14876672, 4259840, 12779520],
   [134973, 2272830, 199732, 133672, 131088, 133152, 16777215, 2796200, 4392208, 133632, 197632, 133120, 14110720,
    10660352, 5457152, 163840, 196608, 131072, 16646144, 15368192, 13828096, 10616832, 12779520, 8519680],
   [282817, 798914, 282949, 2924747, 1332500, 8388607, 266304, 262272, 1331456, 15639234, 5522688, 15706112, 266240,
    794624, 1331200, 2924544, 13975552, 16646144, 262144, 786432, 1310720, 2883584, 5505024, 8650752],
   [798913, 565442, 1855687, 565898, 8388607, 2665000, 524352, 532608, 6050241, 2662912, 14636032, 11176448, 790528,
    532480, 1855488, 2662400, 16580608, 15368192, 786432, 524288, 1835008, 2621440, 4718592, 11010048],
   [1069381, 1331395, 1070340, 16777215, 5326096, 13829428, 1331264, 1847488, 1065216, 16491008, 1049600, 16485648,
    1331200, 3944448, 1064960, 16547840, 5308416, 13828096, 1310720, 1835008, 1048576, 3145728, 5242880, 13631488],
   [2662595, 2138762, 8388607, 2140680, 14879288, 10652192, 2896064, 2662528, 16208128, 2130432, 16207392, 2099200,
    3944448, 2662400, 16531456, 2129920, 14876672, 10616832, 2883584, 2621440, 3145728, 2097152, 14680064,
    10485760],
   [5526805, 16777215, 5326084, 12782120, 4392208, 4394032, 8156484, 8188032, 4194560, 14846464, 4260864, 12781568,
    5525504, 16523264, 5259264, 15368192, 4259840, 12779520, 5505024, 4718592, 5242880, 14680064, 4194304,
    12582912],
   [16777215, 11053610, 12780820, 10652168, 8588336, 8587808, 12382272, 12368520, 13714688, 8389120, 12780544,
    8521728, 16519168, 11051008, 13975552, 10518528, 12779520, 8519680, 8650752, 11010048, 13631488, 10485760,
    12582912, 8388608]]

/-- The sets after nine rounds. -/
def nine : Table :=
  [[1, 1, 1, 1, 1, 1, 1, 195, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [3, 2, 2, 2, 2, 2, 195, 130, 2, 2, 2, 2, 2, 8322, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 276, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
   [10, 8, 8, 8, 8, 8, 8, 138, 8, 8, 8, 8, 8, 8, 8, 33288, 8, 8, 8, 8, 8, 8, 8, 8],
   [20, 16, 16, 16, 16, 16, 16, 16, 276, 16, 16, 16, 16, 16, 16, 16, 1040, 16, 16, 16, 16, 16, 16, 16],
   [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 8224, 32, 32, 32, 32, 32, 32, 32, 2097184, 32, 32],
   [65, 195, 64, 64, 64, 64, 64, 192, 64, 64, 64, 64, 64, 8384, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64],
   [195, 130, 128, 138, 128, 128, 192, 128, 128, 128, 128, 128, 4288, 8320, 128, 41088, 128, 128, 128, 532608, 128,
    128, 128, 128],
   [260, 256, 256, 256, 276, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 1280, 256, 256, 256, 256, 256,
    256, 256],
   [512, 522, 512, 520, 512, 552, 576, 640, 512, 512, 512, 512, 512, 41472, 512, 33280, 512, 133632, 512, 512, 512,
    2130432, 512, 512],
   [1024, 1024, 1300, 1024, 1040, 1072, 1024, 1024, 1280, 1024, 1024, 1024, 1024, 9216, 17664, 1024, 66560, 1024,
    1024, 1024, 1024, 2098176, 1024, 1024],
   [2049, 2048, 2048, 2088, 2096, 2080, 2048, 2176, 2304, 2048, 2048, 2048, 2048, 10240, 2048, 35328, 198656, 2048,
    2048, 526336, 2048, 2099200, 2048, 8521728],
   [4160, 4096, 4096, 4096, 4096, 4096, 4096, 4288, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096,
    4096, 790528, 4096, 4096, 4096, 4096],
   [8192, 8322, 8192, 8192, 8192, 8192, 8384, 8320, 8192, 41472, 8192, 8192, 8192, 8192, 8192, 40960, 8192, 8192,
    794624, 532480, 8192, 2662400, 8192, 8192],
   [16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 24576, 16384, 16384,
    16384, 16384, 16384, 16384, 16384, 2113536, 16384, 16384],
   [32769, 32770, 32768, 33288, 32768, 32768, 32832, 41088, 32768, 33280, 32768, 35328, 36864, 40960, 32768, 32768,
    98304, 32768, 32768, 2662400, 32768, 2129920, 32768, 10518528],
   [65537, 65536, 65540, 65544, 66576, 65568, 65536, 65664, 66816, 65536, 66560, 198656, 69632, 73728, 81920, 98304,
    65536, 65536, 65536, 589824, 5308416, 2162688, 65536, 12779520],
   [131073, 131074, 131076, 131080, 131088, 133152, 131136, 131200, 131328, 133632, 197632, 133120, 131072, 139264,
    147456, 163840, 196608, 131072, 393216, 655360, 131072, 10616832, 12779520, 8519680],
   [262144, 262146, 262144, 262144, 262144, 262144, 266304, 262272, 262144, 262144, 262144, 262144, 266240, 794624,
    282624, 262144, 262144, 262144, 262144, 786432, 262144, 2883584, 5505024, 262144],
   [524289, 524290, 524288, 524296, 524288, 524288, 524352, 532608, 524288, 524288, 524288, 524288, 790528, 532480,
    524288, 2662400, 589824, 524288, 786432, 524288, 1835008, 2621440, 524288, 11010048],
   [1048577, 1048576, 1048576, 1048576, 1048592, 1048576, 1048576, 1048704, 1065216, 1048576, 1048576, 1048576,
    1069056, 1056768, 1064960, 1081344, 5308416, 1048576, 1048576, 1835008, 1048576, 3145728, 1048576, 13631488],
   [2097153, 2097154, 2097156, 2097160, 2097152, 2097184, 2097216, 2097280, 2097152, 2130432, 2098176, 2097152,
    2101248, 2662400, 2113536, 2129920, 2162688, 10616832, 2883584, 2621440, 2097152, 2097152, 14680064, 10485760],
   [4194305, 4194306, 4194308, 4194304, 4194320, 4194336, 4194368, 4194432, 4194560, 4194816, 4260864, 4194304,
    4198400, 4202496, 5259264, 4227072, 4259840, 12779520, 5505024, 4718592, 5242880, 14680064, 4194304, 12582912],
   [8388609, 8388610, 8388612, 8388616, 8388624, 8388640, 8388672, 8388736, 8388864, 8389120, 8389632, 8521728,
    8392704, 8396800, 8404992, 10518528, 12779520, 8519680, 8650752, 11010048, 13631488, 10485760, 12582912,
    8388608]]

lemma first₁ : (next^[5] start₂ == five) = true := by decide +kernel

lemma first₂ : (next^[4] five == nine) = true := by decide +kernel

lemma first₃ : (next^[4] nine == mk fun a _ => 2 ^ (a : ℕ)) = true := by decide +kernel

lemma first : next^[13] start₂ = mk fun a _ => 2 ^ (a : ℕ) := by
  rw [show 13 = 4 + (4 + 5) from rfl, Function.iterate_add_apply, Function.iterate_add_apply, beq_iff_eq.1 first₁,
    beq_iff_eq.1 first₂, beq_iff_eq.1 first₃]

lemma two_index {f : Fin 24 → Fin 24 → Fin 24}
    (h1 : ∀ a a' b, dist (tab a) (tab a') ≤ 1 → dist (tab (f a b)) (tab (f a' b)) ≤ 1)
    (h2 : ∀ a b b', dist (tab b) (tab b') ≤ 1 → dist (tab (f a b)) (tab (f a b')) ≤ 1)
    (hu : ∀ a, f a a = a) (hv : f 0 2 = 0) (a b : Fin 24) : f a b = a := by
  have h0 : Holds₂ f start₂ := fun a b => by
    rw [start₂, get_mk]
    split_ifs with h h
    · subst h; rw [hu]; simp
    · obtain ⟨rfl, rfl⟩ := h; rw [hv]; rfl
    · exact full_spec _
  have hk : ∀ k, Holds₂ f (next^[k] start₂) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => rw [Function.iterate_succ_apply']; exact next_sound h1 h2 ih
  have h13 := hk 13 a b
  rw [first, get_mk] at h13
  exact (Fin.ext (by simpa [Nat.testBit_two_pow] using h13)).symm

lemma tab_zero : tab 0 = 1 := by decide +kernel

lemma between : ∀ v : Fin 24, (ball 0).testBit v = true → (ball 2).testBit v = true → v = 0 ∨ v = 2 := by
  decide +kernel

/-- If F(1, t) = 1, voter 1 is the dictator. -/
lemma dictator {F : Rk 4 → Rk 4 → Rk 4} (hF : Local2 F) (hu : ∀ r, F r r = r) (h : F 1 (tab 2) = 1) (s t : Rk 4) :
    F s t = s := by
  let e := Equiv.ofBijective tab tab_bij
  have he : ∀ r, tab (e.symm r) = r := e.apply_symm_apply
  have hs : ∀ i, e.symm (tab i) = i := e.symm_apply_apply
  have h := two_index (f := fun a b => e.symm (F (tab a) (tab b)))
    (fun a a' b h => by simp only [he]; exact hF.1 _ _ _ h) (fun a b b' h => by simp only [he]; exact hF.2 _ _ _ h)
    (fun a => by simp only [hu, hs]) (by simp only [tab_zero, h]; rw [← tab_zero, hs]) (e.symm s) (e.symm t)
  have := congrArg tab h
  simpa only [he] using this

end Four

/-- Every local unanimous rule of two voters on four alternatives is a dictatorship. -/
theorem dict_four : Dict 4 := by
  intro F hF hu
  let e := Equiv.ofBijective Four.tab Four.tab_bij
  have he : ∀ r, Four.tab (e.symm r) = r := e.apply_symm_apply
  have d : dist (Four.tab 0) (Four.tab 2) ≤ 1 := Four.nbrs_spec 0 2 (by decide)
  -- F(1, t) is 1 or t
  have hv : F 1 (Four.tab 2) = 1 ∨ F 1 (Four.tab 2) = Four.tab 2 := by
    rw [← Four.tab_zero, ← he (F (Four.tab 0) (Four.tab 2))]
    refine (Four.between _ (Four.ball_spec 0 _ ?_) (Four.ball_spec 2 _ ?_)).imp (congrArg _) (congrArg _)
    · rw [he]; have := hF.2 (Four.tab 0) _ _ d; rwa [hu] at this
    · rw [he]; have := hF.1 _ _ (Four.tab 2) ((dist_symm _ _).trans_le d); rwa [hu] at this
  refine hv.imp (Four.dictator hF hu) fun h s t => ?_
  -- exchange the voters and rename by t
  have inv : ∀ r : Rk 4, rename (Four.tab 2) (rename (Four.tab 2) r) = r := by
    have : Four.tab 2 * Four.tab 2 = 1 := by decide +kernel
    intro r
    rw [rename, rename, mul_assoc, ← mul_inv_rev, this, inv_one, mul_one]
  have i1 : rename (Four.tab 2) 1 = Four.tab 2 := by decide +kernel
  have i2 : rename (Four.tab 2) (Four.tab 2) = 1 := by simp [rename]
  have := Four.dictator (F := fun s t => rename (Four.tab 2) (F (rename (Four.tab 2) t) (rename (Four.tab 2) s)))
    ⟨fun s s' t h => by rw [dist_rename]; exact hF.2 _ _ _ (by rwa [dist_rename]),
      fun s t t' h => by rw [dist_rename]; exact hF.1 _ _ _ (by rwa [dist_rename])⟩
    (fun r => by rw [hu, inv]) (by rw [i2, i1, h, i2]) (rename (Four.tab 2) t) (rename (Four.tab 2) s)
  rw [inv, inv] at this
  rw [← inv (F s t), this, inv]

/-- **Proposition 14**: from four alternatives on, every local unanimous rule of two voters is a dictatorship. -/
theorem two_voters (n : ℕ) (hn : 4 ≤ n) : Dict n := prop14 dict_four n hn

end Permutohedron
