import OMAReductions.R_oeis_a254680_R1
import Mathlib

/-!
# oeis-a254680.R1.H1: Finite verification for 1 ≤ n ≤ 100

For every `1 ≤ n ≤ 100` we exhibit a positive integer `m` with `r m = n`.
We double the equation `x(x+1)/2 + (2y)^2 + z(3z+1)/2 = m` to the division-free integer form
`x(x+1) + 8y^2 + z(3z+1) = 2m`, evaluate the number of solutions via a two-pointer scan
`(y ↑, z ↓)` inside each slice `x` using verified upper bounds `(bx, by_, bz)`, prove exact
equality with `OMA.S_oeis_a254680.r m`, and verify all 100 witnesses via kernel `decide`.
-/

namespace A254680H1

open OMA.S_oeis_a254680

def tri (x : ℕ) : ℕ := x * (x + 1) / 2
def pent (z : ℕ) : ℕ := z * (3 * z + 1) / 2

def tri2 (x : ℕ) : ℕ := x * (x + 1)
def sq2 (y : ℕ) : ℕ := 8 * y * y
def pent2 (z : ℕ) : ℕ := z * (3 * z + 1)

lemma two_mul_tri (x : ℕ) : 2 * tri x = tri2 x := by
  have h : x * (x + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [Nat.mul_mod, Nat.add_mod, hx]
  dsimp [tri, tri2]
  omega

lemma two_mul_pent (z : ℕ) : 2 * pent z = pent2 z := by
  have h : z * (3 * z + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;> simp [Nat.mul_mod, Nat.add_mod, hz]
  dsimp [pent, pent2]
  omega

lemma two_mul_sq (y : ℕ) : 2 * (2 * y) ^ 2 = sq2 y := by
  dsimp [sq2]
  ring

lemma eq_iff_double (x y z m : ℕ) :
    x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = m ↔
      tri2 x + sq2 y + pent2 z = 2 * m := by
  have h1 := two_mul_tri x
  have h2 := two_mul_pent z
  have h3 := two_mul_sq y
  dsimp [tri] at h1
  dsimp [pent] at h2
  omega

lemma tri_ge (x : ℕ) : x ≤ tri x := by
  have h := two_mul_tri x
  have : 2 * x ≤ tri2 x := by rcases x with _ | x <;> dsimp [tri2] <;> nlinarith
  omega

lemma pent_ge (z : ℕ) : z ≤ pent z := by
  have h := two_mul_pent z
  have : 2 * z ≤ pent2 z := by rcases z with _ | z <;> dsimp [pent2] <;> nlinarith
  omega

lemma sq2_ge (y : ℕ) : y ≤ sq2 y := by
  rcases y with _ | y <;> dsimp [sq2] <;> nlinarith

lemma pent2_ge (z : ℕ) : z ≤ pent2 z := by
  dsimp [pent2]
  nlinarith

lemma tri2_mono : Monotone tri2 := by
  intro a b hab
  dsimp [tri2]
  nlinarith

lemma sq2_strictMono : StrictMono sq2 := by
  intro a b hab
  dsimp [sq2]
  nlinarith

lemma pent2_strictMono : StrictMono pent2 := by
  intro a b hab
  dsimp [pent2]
  nlinarith

abbrev Sol (rem2 : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (rem2 + 1) ×ˢ Finset.range (rem2 + 1)).filter fun p =>
    sq2 p.1 + pent2 p.2 = rem2

abbrev RemSol (rem2 y z : ℕ) : Finset (ℕ × ℕ) :=
  (Sol rem2).filter fun p => y ≤ p.1 ∧ p.2 ≤ z

lemma remSol_init (rem2 bz : ℕ) (hbz : rem2 < pent2 (bz + 1)) : RemSol rem2 0 bz = Sol rem2 := by
  ext ⟨y, z⟩
  simp only [RemSol, Finset.mem_filter, zero_le, true_and]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  by_contra hlt
  have hge : bz + 1 ≤ z := Nat.lt_of_not_ge hlt
  have := pent2_strictMono.monotone hge
  have heq : sq2 y + pent2 z = rem2 := h.2
  omega

def goYZ (rem2 y z acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | f + 1 =>
    let v := sq2 y + pent2 z
    if v < rem2 then goYZ rem2 (y + 1) z acc f
    else if v = rem2 then
      if z = 0 then acc + 1
      else goYZ rem2 (y + 1) (z - 1) (acc + 1) f
    else
      if z = 0 then acc
      else goYZ rem2 y (z - 1) acc f

lemma goYZ_spec (f : ℕ) :
    ∀ rem2 by_ y z acc,
      rem2 < sq2 (by_ + 1) →
      (by_ + 2 - y) + z + 1 ≤ f →
      (∀ y' z', y ≤ y' → z < z' → sq2 y' + pent2 z' ≠ rem2) →
      goYZ rem2 y z acc f = acc + (RemSol rem2 y z).card := by
  induction f with
  | zero =>
    intro rem2 by_ y z acc _ hf _
    omega
  | succ f ih =>
    intro rem2 by_ y z acc hby hf hinv
    unfold goYZ
    set v := sq2 y + pent2 z
    by_cases hvlt : v < rem2
    · rw [if_pos hvlt]
      have hyb : y ≤ by_ := by
        by_contra hgt
        have h1 : by_ + 1 ≤ y := Nat.lt_of_not_ge hgt
        have h2 : sq2 (by_ + 1) ≤ sq2 y := sq2_strictMono.monotone h1
        omega
      have hf' : (by_ + 2 - (y + 1)) + z + 1 ≤ f := by omega
      have heq : RemSol rem2 (y + 1) z = RemSol rem2 y z := by
        ext ⟨y', z'⟩
        simp only [RemSol, Sol, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨h1, hy1, hz1⟩
          exact ⟨h1, Nat.le_of_succ_le hy1, hz1⟩
        · rintro ⟨⟨⟨hy', hz'⟩, heqv⟩, hy0, hz0⟩
          refine ⟨⟨⟨hy', hz'⟩, heqv⟩, ?_, hz0⟩
          rcases eq_or_lt_of_le hy0 with rfl | hlt
          · have hle : pent2 z' ≤ pent2 z := pent2_strictMono.monotone hz0
            omega
          · exact hlt
      rw [ih rem2 by_ (y + 1) z acc hby hf' (fun y' z' hy' hz' => hinv y' z' (Nat.le_of_succ_le hy') hz'), heq]
    · rw [if_neg hvlt]
      by_cases hveq : v = rem2
      · rw [if_pos hveq]
        have hy_mem : y < rem2 + 1 := by
          have := sq2_ge y
          omega
        have hz_mem : z < rem2 + 1 := by
          have := pent2_ge z
          omega
        by_cases hz0 : z = 0
        · rw [if_pos hz0]
          subst hz0
          have hsing : RemSol rem2 y 0 = {(y, 0)} := by
            ext ⟨y', z'⟩
            simp only [RemSol, Sol, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨_, heqv⟩, hy0, hz0'⟩
              have hz_eq : z' = 0 := Nat.le_zero.mp hz0'
              subst hz_eq
              have hsq : sq2 y' = sq2 y := by omega
              exact ⟨sq2_strictMono.injective hsq, rfl⟩
            · rintro ⟨rfl, rfl⟩
              exact ⟨⟨⟨hy_mem, hz_mem⟩, hveq⟩, le_rfl, le_rfl⟩
          rw [hsing, Finset.card_singleton]
        · rw [if_neg hz0]
          have hyb : y ≤ by_ := by
            by_contra hgt
            have h1 : by_ + 1 ≤ y := Nat.lt_of_not_ge hgt
            have h2 : sq2 (by_ + 1) ≤ sq2 y := sq2_strictMono.monotone h1
            omega
          have hf' : (by_ + 2 - (y + 1)) + (z - 1) + 1 ≤ f := by omega
          have hinv' : ∀ y' z', y + 1 ≤ y' → z - 1 < z' → sq2 y' + pent2 z' ≠ rem2 := by
            intro y' z' hy' hz'
            have hzl : z ≤ z' := by omega
            have hp : pent2 z ≤ pent2 z' := pent2_strictMono.monotone hzl
            have hys : sq2 y < sq2 y' := sq2_strictMono hy'
            omega
          have heq : RemSol rem2 y z = insert (y, z) (RemSol rem2 (y + 1) (z - 1)) := by
            ext ⟨y', z'⟩
            simp only [RemSol, Sol, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_insert, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨⟨hy', hz'⟩, heqv⟩, hy0, hz0'⟩
              rcases eq_or_lt_of_le hy0 with rfl | hylt
              · left
                have : pent2 z' = pent2 z := by omega
                exact ⟨rfl, pent2_strictMono.injective this⟩
              · right
                refine ⟨⟨⟨hy', hz'⟩, heqv⟩, hylt, ?_⟩
                have hys : sq2 y < sq2 y' := sq2_strictMono hylt
                have hpl : pent2 z' < pent2 z := by omega
                have hzlt : z' < z := pent2_strictMono.lt_iff_lt.mp hpl
                omega
            · rintro (⟨rfl, rfl⟩ | ⟨h1, hy1, hz1⟩)
              · exact ⟨⟨⟨hy_mem, hz_mem⟩, hveq⟩, le_rfl, le_rfl⟩
              · exact ⟨h1, Nat.le_of_succ_le hy1, le_trans hz1 (Nat.sub_le z 1)⟩
          have hnotmem : (y, z) ∉ RemSol rem2 (y + 1) (z - 1) := by
            simp only [RemSol, Finset.mem_filter]
            intro h
            omega
          rw [ih rem2 by_ (y + 1) (z - 1) (acc + 1) hby hf' hinv', heq, Finset.card_insert_of_notMem hnotmem]
          omega
      · rw [if_neg hveq]
        have hvgt : rem2 < v := by omega
        by_cases hz0 : z = 0
        · rw [if_pos hz0]
          subst hz0
          have hemp : RemSol rem2 y 0 = ∅ := by
            ext ⟨y', z'⟩
            simp only [RemSol, Sol, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.notMem_empty, iff_false, not_and]
            rintro ⟨_, heqv⟩ hy0 hz0'
            have hz_eq : z' = 0 := Nat.le_zero.mp hz0'
            subst hz_eq
            have hle : sq2 y ≤ sq2 y' := sq2_strictMono.monotone hy0
            omega
          rw [hemp, Finset.card_empty, Nat.add_zero]
        · rw [if_neg hz0]
          have hf' : (by_ + 2 - y) + (z - 1) + 1 ≤ f := by omega
          have hinv' : ∀ y' z', y ≤ y' → z - 1 < z' → sq2 y' + pent2 z' ≠ rem2 := by
            intro y' z' hy' hz'
            rcases eq_or_lt_of_le (show z ≤ z' by omega) with rfl | hlt
            · have hle : sq2 y ≤ sq2 y' := sq2_strictMono.monotone hy'
              omega
            · exact hinv y' z' hy' hlt
          have heq : RemSol rem2 y z = RemSol rem2 y (z - 1) := by
            ext ⟨y', z'⟩
            simp only [RemSol, Sol, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            constructor
            · rintro ⟨⟨⟨hy', hz'⟩, heqv⟩, hy0, hz0'⟩
              refine ⟨⟨⟨hy', hz'⟩, heqv⟩, hy0, ?_⟩
              rcases eq_or_lt_of_le hz0' with rfl | hlt
              · have hle : sq2 y ≤ sq2 y' := sq2_strictMono.monotone hy0
                omega
              · omega
            · rintro ⟨h1, hy0, hz1⟩
              exact ⟨h1, hy0, le_trans hz1 (Nat.sub_le z 1)⟩
          rw [ih rem2 by_ y (z - 1) acc hby hf' hinv', heq]

def countYZ (rem2 by_ bz : ℕ) : ℕ :=
  goYZ rem2 0 bz 0 (by_ + bz + 3)

lemma countYZ_eq (rem2 m2 by_ bz : ℕ) (hrm : rem2 ≤ m2)
    (hby : m2 < sq2 (by_ + 1)) (hbz : m2 < pent2 (bz + 1)) :
    countYZ rem2 by_ bz = (Sol rem2).card := by
  dsimp [countYZ]
  rw [goYZ_spec _ rem2 by_ 0 bz 0 (by omega) (by omega) ?_, Nat.zero_add,
    remSol_init rem2 bz (by omega)]
  intro y' z' _ hz
  have h1 : bz + 1 ≤ z' := hz
  have h2 := pent2_strictMono.monotone h1
  omega

def goX (m2 by_ bz : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc + countYZ m2 by_ bz
  | x + 1, acc =>
    let tx := tri2 (x + 1)
    let acc' := if tx ≤ m2 then acc + countYZ (m2 - tx) by_ bz else acc
    goX m2 by_ bz x acc'

def rFast (m bx by_ bz : ℕ) : ℕ := goX (2 * m) by_ bz bx 0

lemma goX_eq (m2 by_ bz : ℕ) (hby : m2 < sq2 (by_ + 1)) (hbz : m2 < pent2 (bz + 1)) :
    ∀ k acc,
      goX m2 by_ bz k acc =
        acc + ∑ x ∈ Finset.range (k + 1), if tri2 x ≤ m2 then (Sol (m2 - tri2 x)).card else 0 := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp [goX, countYZ_eq m2 m2 by_ bz le_rfl hby hbz, tri2]
  | succ k ih =>
    intro acc
    unfold goX
    rw [ih, Finset.sum_range_succ (n := k + 1)]
    split_ifs with h
    · rw [countYZ_eq (m2 - tri2 (k + 1)) m2 by_ bz (Nat.sub_le _ _) hby hbz]
      omega
    · omega

lemma r_eq_rFast (m bx by_ bz : ℕ)
    (hbx : 2 * m < tri2 (bx + 1)) (hby : 2 * m < sq2 (by_ + 1)) (hbz : 2 * m < pent2 (bz + 1)) :
    r m = rFast m bx by_ bz := by
  dsimp [rFast]
  rw [goX_eq (2 * m) by_ bz hby hbz, Nat.zero_add]
  let S : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun p => p.1 * (p.1 + 1) / 2 + (2 * p.2.1) ^ 2 + p.2.2 * (3 * p.2.2 + 1) / 2 = m)
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ × ℕ => p.1)
    (t := Finset.range (bx + 1))]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases htx : tri2 x ≤ 2 * m
    · rw [if_pos htx]
      refine Finset.card_bij (fun p _ => (p.2.1, p.2.2)) ?_ ?_ ?_
      · intro ⟨x', y, z⟩ hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpS, hx'⟩
        dsimp only at hx'
        dsimp only [S] at hpS
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
          Finset.mem_range, Finset.mem_range] at hpS
        rcases hpS with ⟨⟨_, _, _⟩, heq⟩
        have heq2 : tri2 x + sq2 y + pent2 z = 2 * m := by
          rw [← hx']
          exact (eq_iff_double x' y z m).mp heq
        have hy_b : y < 2 * m - tri2 x + 1 := by
          have := sq2_ge y
          omega
        have hz_b : z < 2 * m - tri2 x + 1 := by
          have := pent2_ge z
          omega
        simp only [Sol, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hy_b, hz_b⟩, by omega⟩
      · intro ⟨x1, y1, z1⟩ hp1 ⟨x2, y2, z2⟩ hp2 heq
        rw [Finset.mem_filter] at hp1 hp2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Prod.ext (hp1.2.trans hp2.2.symm) rfl
      · intro ⟨y, z⟩ hyz
        simp only [Sol, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hyz
        rcases hyz with ⟨⟨_, _⟩, heq2⟩
        refine ⟨(x, y, z), ?_, rfl⟩
        have htri := two_mul_tri x
        have htg := tri_ge x
        have hsq := two_mul_sq y
        have hsqg : y ≤ (2 * y) ^ 2 := by rcases y with _ | y <;> nlinarith
        have hpe := two_mul_pent z
        have hpg := pent_ge z
        have hx_m : x < m + 1 := by omega
        have hy_m : y < m + 1 := by omega
        have hz_m : z < m + 1 := by omega
        rw [Finset.mem_filter]
        refine ⟨?_, rfl⟩
        dsimp only [S]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
          Finset.mem_range, Finset.mem_range]
        refine ⟨⟨hx_m, hy_m, hz_m⟩, ?_⟩
        dsimp only
        rw [eq_iff_double]
        omega
    · rw [if_neg htx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨x', y, z⟩ hp hx'
      dsimp only [S] at hp
      rw [Finset.mem_filter] at hp
      dsimp only at hx'
      have heq2 : tri2 x + sq2 y + pent2 z = 2 * m := by
        rw [← hx']
        exact (eq_iff_double x' y z m).mp hp.2
      omega
  · intro ⟨x, y, z⟩ hp
    simp only [Finset.mem_coe] at hp
    dsimp only [S] at hp
    rw [Finset.mem_filter] at hp
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    have hxge : bx + 1 ≤ x := Nat.not_lt.mp hlt
    have htr := tri2_mono hxge
    have heq2 := (eq_iff_double x y z m).mp hp.2
    omega

def wits : List (ℕ × ℕ × ℕ × ℕ) := [
  (1, 1, 0, 0), (3, 2, 0, 1), (7, 3, 1, 2), (17, 5, 2, 3), (21, 6, 2, 3),
  (51, 9, 3, 5), (66, 11, 4, 6), (72, 11, 4, 6), (157, 17, 6, 10), (147, 16, 6, 9),
  (121, 15, 5, 8), (136, 16, 5, 9), (246, 21, 7, 12), (297, 23, 8, 13), (332, 25, 9, 14),
  (367, 26, 9, 15), (402, 27, 10, 16), (506, 31, 11, 18), (547, 32, 11, 18), (577, 33, 12, 19),
  (677, 36, 13, 21), (796, 39, 14, 22), (892, 41, 14, 24), (731, 37, 13, 21), (926, 42, 15, 24),
  (1216, 48, 17, 28), (1116, 46, 16, 27), (976, 43, 15, 25), (1181, 48, 17, 27), (1402, 52, 18, 30),
  (1556, 55, 19, 32), (1416, 52, 18, 30), (1507, 54, 19, 31), (1496, 54, 19, 31), (2287, 67, 23, 38),
  (1622, 56, 20, 32), (1977, 62, 22, 36), (2112, 64, 22, 37), (1942, 61, 22, 35), (2131, 64, 23, 37),
  (2017, 63, 22, 36), (2882, 75, 26, 43), (2767, 73, 26, 42), (2501, 70, 25, 40), (3162, 79, 28, 45),
  (3671, 85, 30, 49), (3097, 78, 27, 45), (3187, 79, 28, 45), (3047, 77, 27, 44), (3762, 86, 30, 49),
  (3867, 87, 31, 50), (2952, 76, 27, 44), (4356, 92, 33, 53), (4111, 90, 32, 52), (4826, 97, 34, 56),
  (5112, 100, 35, 58), (5211, 101, 36, 58), (4811, 97, 34, 56), (4686, 96, 34, 55), (5461, 104, 36, 60),
  (4917, 98, 35, 57), (5596, 105, 37, 60), (5406, 103, 36, 59), (5372, 103, 36, 59), (6256, 111, 39, 64),
  (5346, 102, 36, 59), (6267, 111, 39, 64), (5882, 107, 38, 62), (5176, 101, 35, 58), (7166, 119, 42, 68),
  (7572, 122, 43, 70), (8657, 131, 46, 75), (7607, 122, 43, 71), (8146, 127, 45, 73), (8137, 127, 45, 73),
  (9207, 135, 47, 78), (6802, 116, 41, 67), (8976, 133, 47, 77), (8881, 132, 47, 76), (9431, 136, 48, 79),
  (8916, 133, 47, 76), (8661, 131, 46, 75), (9046, 134, 47, 77), (9257, 135, 48, 78), (9376, 136, 48, 78),
  (10307, 143, 50, 82), (10652, 145, 51, 84), (10432, 143, 51, 83), (10806, 146, 51, 84), (11686, 152, 54, 88),
  (10377, 143, 50, 83), (10986, 147, 52, 85), (13116, 161, 57, 93), (12427, 157, 55, 90), (13492, 163, 58, 94),
  (14212, 168, 59, 97), (12941, 160, 56, 92), (13162, 161, 57, 93), (15122, 173, 61, 100), (15676, 176, 62, 102)
]

def checkOne (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let m := w.1; let bx := w.2.1; let by_ := w.2.2.1; let bz := w.2.2.2
  decide (0 < m) && decide (2 * m < tri2 (bx + 1)) && decide (2 * m < sq2 (by_ + 1)) &&
    decide (2 * m < pent2 (bz + 1)) && (rFast m bx by_ bz == n)

lemma checkOne_sound (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) (h : checkOne n w = true) :
    0 < w.1 ∧ r w.1 = n := by
  rcases w with ⟨m, bx, by_, bz⟩
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hm0, hbx⟩, hby⟩, hbz⟩, hr⟩
  exact ⟨hm0, (r_eq_rFast m bx by_ bz hbx hby hbz).trans hr⟩

def checkRange (i len : ℕ) : Bool :=
  match len with
  | 0 => true
  | len' + 1 => checkOne (i + 1) (wits.getD i (0, 0, 0, 0)) && checkRange (i + 1) len'

lemma checkRange_spec (len : ℕ) :
    ∀ i, checkRange i len = true →
      ∀ n, i + 1 ≤ n → n ≤ i + len → ∃ m, 0 < m ∧ r m = n := by
  induction len with
  | zero =>
    intro i _ n hn1 hn2
    omega
  | succ len ih =>
    intro i h n hn1 hn2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · exact ⟨_, checkOne_sound _ _ h.1⟩
    · exact ih (i + 1) h.2 n hgt (by omega)

private lemma ok0 : checkRange 0 10 = true := by decide +kernel
private lemma ok1 : checkRange 10 10 = true := by decide +kernel
private lemma ok2 : checkRange 20 10 = true := by decide +kernel
private lemma ok3 : checkRange 30 10 = true := by decide +kernel
private lemma ok4 : checkRange 40 10 = true := by decide +kernel
private lemma ok5 : checkRange 50 10 = true := by decide +kernel
private lemma ok6 : checkRange 60 10 = true := by decide +kernel
private lemma ok7 : checkRange 70 10 = true := by decide +kernel
private lemma ok8 : checkRange 80 10 = true := by decide +kernel
private lemma ok9 : checkRange 90 10 = true := by decide +kernel

end A254680H1

open A254680H1 in
theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := by
  intro n hn100 hn0
  by_cases h10 : n ≤ 10
  · exact checkRange_spec 10 0 ok0 n hn0 h10
  · by_cases h20 : n ≤ 20
    · exact checkRange_spec 10 10 ok1 n (by omega) h20
    · by_cases h30 : n ≤ 30
      · exact checkRange_spec 10 20 ok2 n (by omega) h30
      · by_cases h40 : n ≤ 40
        · exact checkRange_spec 10 30 ok3 n (by omega) h40
        · by_cases h50 : n ≤ 50
          · exact checkRange_spec 10 40 ok4 n (by omega) h50
          · by_cases h60 : n ≤ 60
            · exact checkRange_spec 10 50 ok5 n (by omega) h60
            · by_cases h70 : n ≤ 70
              · exact checkRange_spec 10 60 ok6 n (by omega) h70
              · by_cases h80 : n ≤ 80
                · exact checkRange_spec 10 70 ok7 n (by omega) h80
                · by_cases h90 : n ≤ 90
                  · exact checkRange_spec 10 80 ok8 n (by omega) h90
                  · exact checkRange_spec 10 90 ok9 n (by omega) hn100
