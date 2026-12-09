import OMAReductions.R_oeis_a209320_R1

-- Step oeis-a209320.R1.H1: hypothesis H1 of reduction oeis-a209320.R1
-- Credit: @mkahugu
-- Method: certify a reused pool of practical numbers using descending covering
-- divisor lists (adapted from proofs/oeis-a208243.R1.H1.lean), certify two small
-- prime pools P (with p + 1 practical) and Q (with q - 1 practical) by trial
-- division proved sound via Nat.minFac_sq_le_self, and verify a bit-packed
-- witness table (i, j) with P[i] + Q[j] = 2 * n for 3 <= n <= 3000 in
-- sequential PLift decide +kernel chunks (following @Genbox's PLift trick in
-- proofs/OeisA111291.colton_conjecture.R1.H1.lean).

namespace A209320H1

open OMA.S_oeis_a209320
open Finset

/-- Check that a descending list has no duplicates and each entry is at most
one plus the sum of the entries after it (adapted from proofs/oeis-a208243.R1.H1.lean). -/
private def covering : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∉ ds ∧ d ≤ ds.sum + 1) && covering ds

private theorem covers (ds : List ℕ) (h : covering ds = true) (k : ℕ) (hk : k ≤ ds.sum) :
    ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hd⟩, hds⟩ := h
    simp only [List.sum_cons] at hk
    rw [List.toFinset_cons]
    by_cases ht : k ≤ ds.sum
    · obtain ⟨s, hs, he⟩ := ih hds k ht
      exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih hds (k - d) (by omega)
      have hn : d ∉ s := fun hm => hf (List.mem_toFinset.mp (hs hm))
      exact ⟨insert d s, Finset.insert_subset_insert _ hs,
        by rw [Finset.sum_insert hn, he]; omega⟩

/-- Check a descending covering list of divisors of `m` with sum at least `m`. -/
private def checkPrac (m : ℕ) (ds : List ℕ) : Bool :=
  covering ds && decide (0 < m ∧ m ≤ ds.sum) && ds.all (fun d => decide (m % d = 0))

private theorem practicalOf {m : ℕ} {ds : List ℕ} (h : checkPrac m ds = true) :
    IsPractical m := by
  simp only [checkPrac, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hm, hsum⟩, hdiv⟩ := h
  refine ⟨hm, fun k hk => ?_⟩
  obtain ⟨s, hs, hks⟩ := covers ds hc k (hk.trans hsum)
  refine ⟨s, hs.trans fun d hd => ?_, hks⟩
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hdiv d (List.mem_toFinset.mp hd)), hm.ne'⟩

/-- Trial division checking that `n` has no divisor `k` with `d ≤ k < d + fuel` and `k * k ≤ n`. -/
private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDivFrom n (d + 1) fuel

private theorem noDivFrom_sound (n d fuel : ℕ) (h : noDivFrom n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    intro k hk1 hk2 hksq hdvd
    unfold noDivFrom at h
    split at h
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · split at h
      · simp at h
      · rename_i hle hmod
        by_cases hkd : k = d
        · subst hkd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h k (by omega) (by omega) hksq hdvd

/-- Trial-division primality check for `n < 6400`. -/
private def isPrimeTD (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 6400) && noDivFrom n 2 80

private theorem isPrimeTD_sound {n : ℕ} (h : isPrimeTD n = true) : Nat.Prime n := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, hnd⟩ := h
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_lt : n.minFac < 2 + 80 := by
    by_contra hge
    have : 82 * 82 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hsq
    omega
  exact noDivFrom_sound n 2 80 hnd n.minFac hmf2 hmf_lt
    (by simpa [sq] using hsq) (Nat.minFac_dvd n)

private def pracData0 : List (ℕ × List ℕ) := [
  (2, [2, 1]),
  (4, [4, 2, 1]),
  (6, [3, 2, 1]),
  (8, [8, 4, 2, 1]),
  (12, [6, 4, 2, 1]),
  (16, [16, 8, 4, 2, 1]),
  (18, [9, 6, 3, 2, 1]),
  (20, [10, 5, 4, 2, 1]),
  (28, [14, 7, 4, 2, 1]),
  (30, [15, 10, 6, 3, 2, 1]),
  (32, [32, 16, 8, 4, 2, 1]),
  (40, [20, 10, 8, 4, 2, 1]),
  (42, [21, 14, 7, 3, 2, 1]),
  (54, [27, 18, 9, 6, 3, 2, 1]),
  (60, [30, 20, 12, 6, 4, 2, 1]),
  (66, [33, 22, 11, 6, 3, 2, 1]),
  (72, [36, 24, 12, 8, 4, 2, 1]),
  (80, [40, 20, 16, 8, 4, 2, 1]),
  (88, [44, 22, 11, 8, 4, 2, 1]),
  (100, [50, 25, 20, 10, 5, 4, 2, 1]),
  (104, [52, 26, 13, 8, 4, 2, 1]),
  (108, [54, 36, 18, 12, 6, 4, 2, 1]),
  (112, [56, 28, 16, 8, 4, 2, 1]),
  (140, [70, 35, 28, 14, 7, 4, 2, 1]),
  (150, [75, 50, 30, 15, 10, 6, 3, 2, 1]),
  (156, [78, 52, 26, 13, 6, 4, 2, 1]),
  (162, [81, 54, 27, 18, 9, 6, 3, 2, 1]),
  (180, [90, 45, 20, 12, 6, 4, 2, 1]),
  (192, [96, 64, 32, 16, 8, 4, 2, 1]),
  (196, [98, 49, 28, 14, 7, 4, 2, 1]),
  (198, [99, 66, 33, 22, 11, 6, 3, 2, 1]),
  (200, [100, 50, 25, 10, 8, 4, 2, 1]),
  (234, [117, 78, 39, 26, 13, 6, 3, 2, 1]),
  (240, [120, 60, 30, 16, 8, 4, 2, 1]),
  (256, [256, 128, 64, 32, 16, 8, 4, 2, 1]),
  (272, [136, 68, 34, 17, 16, 8, 4, 2, 1]),
  (294, [147, 98, 49, 21, 14, 7, 3, 2, 1]),
  (308, [154, 77, 44, 28, 14, 7, 4, 2, 1]),
  (312, [156, 104, 52, 26, 13, 8, 4, 2, 1]),
  (336, [168, 112, 56, 28, 16, 8, 4, 2, 1]),
  (348, [174, 116, 58, 29, 3, 12, 6, 4, 2, 1]),
  (352, [176, 88, 44, 32, 16, 8, 4, 2, 1]),
  (360, [180, 120, 60, 30, 15, 8, 4, 2, 1]),
  (368, [184, 92, 46, 23, 16, 8, 4, 2, 1]),
  (380, [190, 95, 76, 38, 20, 10, 5, 4, 2, 1]),
  (390, [195, 130, 78, 39, 26, 13, 6, 3, 2, 1]),
  (396, [198, 132, 66, 44, 22, 12, 6, 4, 2, 1])
]

private def pracData1 : List (ℕ × List ℕ) := [
  (400, [200, 100, 50, 25, 16, 8, 4, 2, 1]),
  (432, [216, 108, 54, 27, 16, 8, 4, 2, 1]),
  (462, [231, 154, 77, 42, 22, 14, 7, 3, 2, 1]),
  (464, [232, 116, 58, 29, 16, 8, 4, 2, 1]),
  (468, [234, 156, 78, 52, 26, 13, 6, 4, 2, 1]),
  (480, [240, 120, 60, 32, 16, 8, 4, 2, 1]),
  (500, [250, 125, 100, 50, 25, 20, 10, 5, 4, 2, 1]),
  (510, [255, 170, 102, 51, 34, 17, 10, 6, 3, 2, 1]),
  (520, [260, 130, 104, 52, 26, 13, 8, 4, 2, 1]),
  (522, [261, 174, 87, 58, 29, 18, 9, 6, 3, 2, 1]),
  (546, [273, 182, 91, 42, 26, 14, 7, 3, 2, 1]),
  (558, [279, 186, 93, 62, 31, 18, 9, 6, 3, 2, 1]),
  (570, [285, 190, 114, 57, 38, 19, 10, 6, 3, 2, 1]),
  (600, [300, 200, 120, 60, 30, 15, 8, 4, 2, 1]),
  (608, [304, 152, 76, 38, 32, 16, 8, 4, 2, 1]),
  (616, [308, 154, 88, 56, 28, 14, 8, 4, 2, 1]),
  (620, [310, 155, 124, 62, 31, 20, 10, 5, 4, 2, 1]),
  (630, [315, 210, 126, 90, 45, 21, 14, 7, 3, 2, 1]),
  (640, [320, 160, 128, 64, 32, 16, 8, 4, 2, 1]),
  (644, [322, 161, 92, 46, 28, 14, 7, 4, 2, 1]),
  (648, [324, 216, 108, 54, 27, 12, 8, 4, 2, 1]),
  (660, [330, 220, 132, 66, 44, 22, 12, 6, 4, 2, 1]),
  (700, [350, 175, 100, 50, 28, 14, 7, 4, 2, 1]),
  (726, [363, 242, 121, 66, 33, 22, 11, 6, 3, 2, 1]),
  (740, [370, 185, 148, 74, 37, 20, 10, 5, 4, 2, 1]),
  (760, [380, 190, 152, 76, 40, 20, 10, 8, 4, 2, 1]),
  (810, [405, 270, 162, 90, 54, 30, 18, 10, 6, 3, 2, 1]),
  (820, [410, 205, 164, 82, 41, 20, 10, 5, 4, 2, 1]),
  (828, [414, 276, 138, 92, 46, 23, 12, 6, 4, 2, 1]),
  (858, [429, 286, 143, 78, 39, 26, 13, 6, 3, 2, 1]),
  (920, [460, 230, 184, 92, 46, 23, 10, 8, 4, 2, 1]),
  (966, [483, 322, 161, 69, 46, 23, 14, 7, 3, 2, 1]),
  (992, [496, 248, 124, 62, 32, 16, 8, 4, 2, 1]),
  (1020, [510, 340, 204, 102, 68, 34, 20, 12, 6, 4, 2, 1]),
  (1032, [516, 344, 172, 86, 43, 24, 12, 8, 4, 2, 1]),
  (1050, [525, 350, 175, 75, 50, 25, 14, 7, 3, 2, 1]),
  (1064, [532, 266, 152, 76, 56, 28, 14, 8, 4, 2, 1]),
  (1088, [544, 272, 136, 68, 64, 32, 16, 8, 4, 2, 1]),
  (1092, [546, 364, 182, 91, 52, 28, 14, 7, 4, 2, 1]),
  (1152, [576, 384, 192, 128, 64, 32, 16, 8, 4, 2, 1]),
  (1216, [608, 304, 152, 76, 64, 32, 16, 8, 4, 2, 1]),
  (1224, [612, 408, 204, 102, 51, 24, 12, 8, 4, 2, 1]),
  (1230, [615, 410, 246, 123, 82, 41, 30, 15, 10, 6, 3, 2, 1]),
  (1232, [616, 308, 176, 112, 56, 28, 16, 8, 4, 2, 1]),
  (1280, [640, 320, 256, 128, 64, 32, 16, 8, 4, 2, 1]),
  (1290, [645, 430, 258, 129, 86, 43, 30, 15, 10, 6, 3, 2, 1]),
  (1296, [648, 432, 216, 108, 54, 27, 16, 8, 4, 2, 1])
]

private def pracData2 : List (ℕ × List ℕ) := [
  (1300, [650, 325, 130, 100, 52, 26, 13, 5, 4, 2, 1]),
  (1302, [651, 434, 217, 93, 62, 42, 21, 14, 7, 3, 2, 1]),
  (1372, [686, 343, 196, 98, 49, 28, 14, 7, 4, 2, 1]),
  (1408, [704, 352, 176, 128, 64, 32, 16, 8, 4, 2, 1]),
  (1428, [714, 357, 204, 102, 51, 28, 14, 7, 4, 2, 1]),
  (1472, [736, 368, 184, 92, 64, 32, 16, 8, 4, 2, 1]),
  (1480, [740, 370, 296, 148, 74, 40, 20, 10, 8, 4, 2, 1]),
  (1530, [765, 510, 306, 170, 102, 51, 34, 18, 10, 6, 3, 2, 1]),
  (1548, [774, 516, 258, 172, 86, 43, 18, 12, 6, 4, 2, 1]),
  (1620, [810, 540, 324, 180, 90, 45, 20, 12, 6, 4, 2, 1]),
  (1664, [832, 416, 208, 128, 64, 32, 16, 8, 4, 2, 1]),
  (1696, [848, 424, 212, 106, 53, 32, 16, 8, 4, 2, 1]),
  (1700, [850, 425, 340, 170, 100, 68, 34, 20, 10, 5, 4, 2, 1]),
  (1722, [861, 574, 287, 123, 82, 42, 21, 14, 7, 3, 2, 1]),
  (1872, [936, 624, 312, 208, 104, 52, 26, 16, 8, 4, 2, 1]),
  (1888, [944, 472, 236, 118, 59, 32, 16, 8, 4, 2, 1]),
  (1932, [966, 644, 322, 161, 92, 46, 28, 14, 7, 4, 2, 1]),
  (1950, [975, 650, 325, 150, 78, 50, 26, 13, 6, 3, 2, 1]),
  (1952, [976, 488, 244, 122, 61, 32, 16, 8, 4, 2, 1]),
  (1998, [999, 666, 333, 222, 111, 74, 37, 18, 9, 6, 3, 2, 1]),
  (2000, [1000, 500, 400, 200, 100, 50, 25, 16, 8, 4, 2, 1]),
  (2028, [1014, 676, 338, 169, 78, 52, 26, 13, 6, 4, 2, 1]),
  (2064, [1032, 688, 344, 172, 86, 48, 24, 16, 8, 4, 2, 1]),
  (2080, [1040, 520, 416, 208, 104, 52, 32, 16, 8, 4, 2, 1]),
  (2088, [1044, 696, 348, 174, 87, 36, 24, 12, 8, 4, 2, 1]),
  (2112, [1056, 704, 352, 192, 96, 64, 32, 16, 8, 4, 2, 1]),
  (2130, [1065, 710, 426, 213, 142, 71, 5, 30, 15, 10, 6, 3, 2, 1]),
  (2142, [1071, 714, 357, 306, 153, 63, 42, 21, 14, 7, 3, 2, 1]),
  (2268, [1134, 756, 378, 189, 108, 54, 28, 14, 7, 4, 2, 1]),
  (2288, [1144, 572, 286, 208, 104, 52, 26, 16, 8, 4, 2, 1]),
  (2296, [1148, 574, 328, 164, 82, 56, 28, 14, 8, 4, 2, 1]),
  (2310, [1155, 770, 462, 330, 165, 77, 42, 22, 14, 7, 3, 2, 1]),
  (2340, [1170, 780, 390, 195, 90, 52, 26, 13, 6, 4, 2, 1]),
  (2392, [1196, 598, 299, 184, 104, 52, 26, 13, 8, 4, 2, 1]),
  (2418, [1209, 806, 403, 186, 93, 78, 39, 26, 13, 6, 3, 2, 1]),
  (2544, [1272, 848, 424, 212, 106, 53, 24, 16, 8, 4, 2, 1]),
  (2550, [1275, 850, 510, 255, 170, 102, 51, 34, 17, 10, 6, 3, 2, 1]),
  (2552, [1276, 638, 319, 232, 116, 88, 44, 22, 11, 8, 4, 2, 1]),
  (2592, [1296, 864, 432, 216, 108, 54, 32, 16, 8, 4, 2, 1]),
  (2660, [1330, 665, 380, 190, 95, 38, 28, 14, 7, 4, 2, 1]),
  (2688, [1344, 896, 448, 224, 128, 64, 32, 16, 8, 4, 2, 1]),
  (2706, [1353, 902, 451, 246, 123, 82, 41, 22, 11, 6, 3, 2, 1]),
  (2720, [1360, 680, 340, 170, 85, 40, 32, 16, 8, 4, 2, 1]),
  (2730, [1365, 910, 546, 273, 182, 91, 42, 26, 14, 7, 3, 2, 1]),
  (2752, [1376, 688, 344, 172, 86, 64, 32, 16, 8, 4, 2, 1]),
  (2754, [1377, 918, 459, 306, 162, 102, 54, 34, 18, 9, 6, 3, 2, 1]),
  (2790, [1395, 930, 558, 310, 186, 93, 62, 31, 18, 10, 6, 3, 2, 1])
]

private def pracData3 : List (ℕ × List ℕ) := [
  (2860, [1430, 715, 572, 286, 143, 65, 52, 26, 13, 5, 4, 2, 1]),
  (2968, [1484, 742, 424, 212, 106, 56, 28, 14, 8, 4, 2, 1]),
  (3000, [1500, 750, 375, 200, 120, 60, 30, 15, 8, 4, 2, 1]),
  (3024, [1512, 756, 432, 216, 112, 56, 28, 16, 8, 4, 2, 1]),
  (3120, [1560, 780, 390, 240, 120, 60, 30, 16, 8, 4, 2, 1]),
  (3136, [1568, 784, 448, 224, 112, 64, 32, 16, 8, 4, 2, 1]),
  (3168, [1584, 792, 396, 198, 99, 48, 32, 16, 8, 4, 2, 1]),
  (3220, [1610, 805, 644, 322, 161, 92, 46, 28, 14, 7, 4, 2, 1]),
  (3256, [1628, 814, 407, 296, 148, 88, 44, 22, 11, 8, 4, 2, 1]),
  (3332, [1666, 833, 476, 238, 196, 98, 49, 28, 14, 7, 4, 2, 1]),
  (3344, [1672, 836, 418, 304, 176, 88, 44, 22, 16, 8, 4, 2, 1]),
  (3392, [1696, 848, 424, 212, 106, 64, 32, 16, 8, 4, 2, 1]),
  (3450, [1725, 1150, 690, 345, 230, 150, 75, 46, 23, 10, 6, 3, 2, 1]),
  (3468, [1734, 1156, 578, 289, 204, 102, 68, 34, 17, 12, 6, 4, 2, 1]),
  (3500, [1750, 875, 700, 350, 175, 100, 50, 28, 14, 7, 4, 2, 1]),
  (3560, [1780, 890, 712, 356, 178, 89, 5, 40, 20, 10, 8, 4, 2, 1]),
  (3608, [1804, 902, 451, 328, 164, 88, 44, 22, 11, 8, 4, 2, 1]),
  (3672, [1836, 1224, 612, 408, 216, 108, 54, 27, 12, 8, 4, 2, 1]),
  (3700, [1850, 925, 740, 370, 185, 148, 74, 37, 20, 10, 5, 4, 2, 1]),
  (3726, [1863, 1242, 621, 414, 207, 162, 81, 54, 27, 18, 9, 6, 3, 2, 1]),
  (3760, [1880, 940, 752, 376, 188, 94, 47, 20, 16, 8, 4, 2, 1]),
  (3822, [1911, 1274, 637, 294, 182, 98, 49, 26, 14, 7, 3, 2, 1]),
  (3834, [1917, 1278, 639, 426, 213, 142, 71, 54, 27, 18, 9, 6, 3, 2, 1]),
  (3848, [1924, 962, 481, 296, 148, 104, 52, 26, 13, 8, 4, 2, 1]),
  (3968, [1984, 992, 496, 248, 128, 64, 32, 16, 8, 4, 2, 1]),
  (4128, [2064, 1376, 688, 344, 172, 96, 48, 32, 16, 8, 4, 2, 1]),
  (4134, [2067, 1378, 689, 106, 318, 159, 78, 39, 26, 13, 6, 3, 2, 1]),
  (4200, [2100, 1400, 840, 420, 210, 120, 60, 30, 15, 8, 4, 2, 1]),
  (4230, [2115, 1410, 846, 470, 282, 141, 94, 47, 30, 18, 10, 6, 3, 2, 1]),
  (4240, [2120, 1060, 530, 265, 106, 80, 40, 20, 16, 8, 4, 2, 1]),
  (4260, [2130, 1420, 852, 426, 284, 142, 71, 30, 20, 12, 6, 4, 2, 1]),
  (4374, [2187, 1458, 729, 486, 243, 162, 81, 54, 27, 18, 9, 6, 3, 2, 1]),
  (4410, [2205, 1470, 882, 630, 315, 147, 98, 49, 21, 14, 7, 3, 2, 1]),
  (4424, [2212, 1106, 632, 316, 158, 79, 56, 28, 14, 8, 4, 2, 1]),
  (4482, [2241, 1494, 747, 498, 249, 166, 83, 54, 27, 18, 9, 6, 3, 2, 1]),
  (4648, [2324, 1162, 664, 332, 166, 83, 56, 28, 14, 8, 4, 2, 1]),
  (4692, [2346, 1564, 782, 391, 276, 138, 92, 46, 23, 12, 6, 4, 2, 1]),
  (4760, [2380, 1190, 680, 340, 170, 85, 56, 28, 14, 8, 4, 2, 1]),
  (4784, [2392, 1196, 598, 368, 208, 104, 52, 26, 16, 8, 4, 2, 1]),
  (4816, [2408, 1204, 688, 344, 172, 112, 56, 28, 16, 8, 4, 2, 1]),
  (4818, [2409, 1606, 803, 438, 219, 146, 73, 33, 22, 11, 6, 3, 2, 1]),
  (5022, [2511, 1674, 837, 558, 279, 186, 93, 62, 31, 18, 9, 6, 3, 2, 1]),
  (5100, [2550, 1700, 1020, 510, 340, 204, 102, 51, 25, 12, 6, 4, 2, 1]),
  (5166, [2583, 1722, 861, 574, 287, 126, 82, 42, 21, 14, 7, 3, 2, 1]),
  (5236, [2618, 1309, 748, 476, 308, 154, 77, 44, 28, 14, 7, 4, 2, 1]),
  (5478, [2739, 1826, 913, 498, 249, 166, 83, 66, 33, 22, 11, 6, 3, 2, 1]),
  (5928, [2964, 1976, 988, 494, 312, 156, 104, 52, 26, 13, 8, 4, 2, 1])
]

private def pracTable : List (ℕ × List ℕ) :=
  pracData0 ++ pracData1 ++ pracData2 ++ pracData3

private def pracVals : List ℕ := pracTable.map Prod.fst

private def pracCheck0 : PLift (pracData0.all (fun x => checkPrac x.1 x.2) = true) :=
  ⟨by decide +kernel⟩

private def pracCheck1 : PLift (pracData1.all (fun x => checkPrac x.1 x.2) = true) :=
  ⟨by decide +kernel⟩

private def pracCheck2 : PLift (pracData2.all (fun x => checkPrac x.1 x.2) = true) :=
  ⟨by decide +kernel⟩

private def pracCheck3 : PLift (pracData3.all (fun x => checkPrac x.1 x.2) = true) :=
  ⟨by decide +kernel⟩

private theorem pracTable_all : pracTable.all (fun x => checkPrac x.1 x.2) = true := by
  simp only [pracTable, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨pracCheck0.down, pracCheck1.down⟩, pracCheck2.down⟩, pracCheck3.down⟩

private theorem mem_pracVals_practical {m : ℕ} (hm : m ∈ pracVals) : IsPractical m := by
  obtain ⟨⟨m', ds⟩, hmem, rfl⟩ := List.mem_map.mp hm
  exact practicalOf (List.all_eq_true.mp pracTable_all _ hmem)

private def plusWord (k : ℕ) : ℕ :=
  if k < 2 then
    if k < 1 then
      0xc285ec2de1670ad84dc26612508783bc1d20c706282fc16609504581ac0ce04f02380ec06a02900f8074026011005801c00a003
    else
      0x267933498e47f22190fc84e4192038fec7be3971ac8cec6522e31498a1c50626b12f895c47222d10487f43e61df0e9873c39a1af
  else
    if k < 3 then
      0x53fa98d43e9f74faa7bd2e2923482a3bd1b685d428a0fd04e80f3f59f3cf9a79f3ce9e2ce9e6b935199fcca65bf2c99454a124ff
    else
      if k < 4 then
        0x957ca5e4a71818a3c4e622b0a3842c09603ef7f783bbe5ddae5770bb79db56d8b6bcb4fda1ed0362fb0bd79ebb7572ab05552a9f
      else
        0x1727ab2cfae73b2d1

private def plusVal (i : ℕ) : ℕ := (plusWord (i / 32) >>> (13 * (i % 32))) % 8192

private def minusWord (k : ℕ) : ℕ :=
  if k < 2 then
    if k < 1 then
      0xc886342c215d0a884e42020f106383141820b5051827412e07103681940b204902180f405602900f8074026011006801c00a003
    else
      0x2c09574a2e515288942c99e4c124091148364091fe8f1c6b633d19a8cac5f22d715e8a545022771348964476223105882439e1b1
  else
    if k < 3 then
      0x5ccacb55ceac1555aa4d502a214fba56524a90747ca3750be853420a0a50427ed3e79e7cf1a7613a89aecd4265530697ecb92595
    else
      0x1567a3ad0be7db39f968c8a63070a5848c21e0d3021777bac5d1ee7572cb635972c95630b105862bb9

private def minusVal (j : ℕ) : ℕ := (minusWord (j / 32) >>> (13 * (j % 32))) % 8192

private def checkPlusAt (vals : List ℕ) (i : ℕ) : Bool :=
  let p := plusVal i
  isPrimeTD p && vals.any (fun m => m == p + 1)

private def checkPlusBlock (start len : ℕ) : Bool :=
  let vals := pracVals
  (List.range len).all (fun k => checkPlusAt vals (start + k))

private theorem checkPlusBlock_at {start len i : ℕ}
    (hb : checkPlusBlock start len = true) (hlo : start ≤ i) (hhi : i < start + len) :
    Nat.Prime (plusVal i) ∧ IsPractical (plusVal i + 1) := by
  have h := List.all_eq_true.mp hb (i - start) (List.mem_range.mpr (by omega))
  rw [show start + (i - start) = i by omega] at h
  simp only [checkPlusAt, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hp, m, hm, hmeq⟩ := h
  exact ⟨isPrimeTD_sound hp, hmeq ▸ mem_pracVals_practical hm⟩

private def plusCheck0 : PLift (checkPlusBlock 0 66 = true) := ⟨by decide +kernel⟩
private def plusCheck1 : PLift (checkPlusBlock 66 67 = true) := ⟨by decide +kernel⟩

private theorem plusVal_ok {i : ℕ} (hi : i < 133) :
    Nat.Prime (plusVal i) ∧ IsPractical (plusVal i + 1) := by
  by_cases h : i < 66
  · exact checkPlusBlock_at plusCheck0.down (Nat.zero_le _) h
  · exact checkPlusBlock_at plusCheck1.down (by omega) (by omega)

private def checkMinusAt (vals : List ℕ) (j : ℕ) : Bool :=
  let q := minusVal j
  isPrimeTD q && vals.any (fun m => m == q - 1)

private def checkMinusBlock (start len : ℕ) : Bool :=
  let vals := pracVals
  (List.range len).all (fun k => checkMinusAt vals (start + k))

private theorem checkMinusBlock_at {start len j : ℕ}
    (hb : checkMinusBlock start len = true) (hlo : start ≤ j) (hhi : j < start + len) :
    Nat.Prime (minusVal j) ∧ IsPractical (minusVal j - 1) := by
  have h := List.all_eq_true.mp hb (j - start) (List.mem_range.mpr (by omega))
  rw [show start + (j - start) = j by omega] at h
  simp only [checkMinusAt, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hq, m, hm, hmeq⟩ := h
  exact ⟨isPrimeTD_sound hq, hmeq ▸ mem_pracVals_practical hm⟩

private def minusCheck0 : PLift (checkMinusBlock 0 60 = true) := ⟨by decide +kernel⟩
private def minusCheck1 : PLift (checkMinusBlock 60 61 = true) := ⟨by decide +kernel⟩

private theorem minusVal_ok {j : ℕ} (hj : j < 121) :
    Nat.Prime (minusVal j) ∧ IsPractical (minusVal j - 1) := by
  by_cases h : j < 60
  · exact checkMinusBlock_at minusCheck0.down (Nat.zero_le _) h
  · exact checkMinusBlock_at minusCheck1.down (by omega) (by omega)

/-- Bit-packed table of witness index pairs (i, j) for 3 <= n <= 3000. -/
private def witWord (k : ℕ) : ℕ :=
  if k < 47 then
    if k < 23 then
      if k < 11 then
        if k < 5 then
          if k < 2 then
            if k < 1 then
              0x9050904080400090903080309020901090008000703060307020701070006000503040305020501050004000301030002020201020001000000000000000000
            else
              0xf041003090c1002100110000f010f00070c0e020e010e000c060d030b070d020d010d000c04060a0b050c0308080c020c010c000b020b010b000a020a010a00
          else
            if k < 3 then
              0x81014021401140013051304061012051303100a1302130113001202120112001102110111000c0c0f080d0a0b0c100710060f070f06060e070d100510040f05
            else
              if k < 4 then
                0x110d18031609180218011800130c17081608120c1508081217071706160615071506100e17051704160415051703160317021701170016001501150013071403
              else
                0x1a011a000917180b19090f14170e160e170d180a1908150d18091011110f19071906140d18080e11170c19051904180718061903130d1902190119001804160a
        else
          if k < 8 then
            if k < 6 then
              0x1d061c071c0616110b191d051d041c051c041d0313141d021d011d001c011c0011141b0316101b021b011b00170f190c0e151a051a04190b05191a030d151a02
            else
              if k < 7 then
                0xb1e20031f0820022001200013171f071f061e071e061d0b11171f051f041e051e041f03091d1f021f011f001e011e0017141b0a1d081a0c1c081612051d1d07
              else
                0x1a131f0e171921081d101e0d1c1019162107210619151c0f20090423210521040d1f1e0c21031f0b210221012100200720061f0a11191e0a1f09200520041912
          else
            if k < 9 then
              0x2500200f210e191a240524042208151d2403161c2402240124001c141e101d12230523042204200d230322032302230123002200210a0d20111d21090126200c
            else
              if k < 10 then
                0x280228012800260726062703240c2702270127002604191c112226030e26260226012600250725061f131e14230b220b250525041d151a172503220a25022501
              else
                0x2a08290a1725270c29092a072a06270b240f280929082a052a04270a250d2a0329062a022a012a002807290529041c1926092903280529022901290028031f16
      else
        if k < 17 then
          if k < 14 then
            if k < 12 then
              0x2d012d0025122b0a2c072c062b090f2d2610290e2c052c042b082a0c2c0319242c022c012c001c1e2411270e23142b052b041c1d2a092b03280c2b022b012b00
            else
              if k < 13 then
                0x2e052f022f012f002e032d0a2e022e012e00201e2a102b0e2c0c2b0d2d082a0f2c0b271123172d072d06142b2c0a1d20132c2d052d041e1e211a2d03280f2d02
              else
                0x2a152f0b310731060633182d30092f0a310531042f09261731032d0e31023101310030073006271624192f072f0630053004162e2e0730032f04300230013000
          else
            if k < 15 then
              0x2d131c2b2a182d122e0f29190d331b2b281a2d11310c300e2b15300d310b2f0e2c142f0d1f271a2b310a192f2e0d31092d10300c2c11192e281731082b132022
            else
              if k < 16 then
                0x232532092f131e2c24232f122e143208271f1e2b2e122f11320732062d151c2d2e11291b320532042221261e3203271c320232013200300f310e271b310d2f0f
              else
                0x34092723350735062721202d34082d1a350535041931340735032f16350235013500340534042b1b320c340322273402340134002c193303291f330233013300
        else
          if k < 20 then
            if k < 18 then
              0x2d1f123536091037232c340e2727340d36082f1a350c330e2726360736062d1c2e1932102f18360536042d1b320f360329213602360136002c1d35082b1f1c30
            else
              if k < 19 then
                0x252d370a2f1f301e3709103b2130360e2928360d37082d20350f301c2729370737062f1c2e1d301b2728370537042f1b321437032b21370237013700350d360a
              else
                0x321a380a3219390838092a2b3415272e390739063808370d33152f20390539043806262d39032d24390239013900370c35113803311d3802380138003313272a
          else
            if k < 21 then
              0x3c0834193b08103d3d073d063c063b073b06380e3d053d043c043b053d033c033d023d013d003c003b013b003a023a013a00370f390a380b243039092f212a2c
            else
              if k < 22 then
                0x3d0d3e073e063b0d3a0e38113a0d3e053e04331d37153e033d0c3e023e013e003d0b3c0b3a0c3b0b381036173d0a3c0a35193d093c0937143b092b2e321e3d08
              else
                0x40083f0a322539153f094007400638162e2d3e0c3f08400540043e0b3d0f40033f064002400140003a0f3f053f04371739123f03351d3f023f013f003d0e3c0e
    else
      if k < 35 then
        if k < 29 then
          if k < 26 then
            if k < 24 then
              0x4200400d3b15381a21393a154108371d35233f0e352241074106400c312e1d3c3d14410541043b143d1241033a1441024101410040093f0b312c3e0d2733361e
            else
              if k < 25 then
                0x3a193d183c1836254308410e322c42091d3e43074306381c3d1742083e13430543043e12420743033f104302430143004205420419411a3f4203410a42024201
              else
                0x440841113a1d430e1d42440744063f162c343e173f15440544042736420d440341104402440144002835430b2d3337223d1a3e16420c430a3f133b1943093f12
          else
            if k < 27 then
              0x4600440d421241162c3545054504362c421145033230450245014500431038243922440b3c1f430f3b1f3e1a3d1e440a41133b1e44094112420f40163e183b1d
            else
              if k < 28 then
                0x3a25431638291a44460a3c24313446094118372c4410450b3d2246083e1f440f3b21450a46074606450943144313223d460546044508401946033e1c46024601
              else
                0x44153e24392c411d451014464318411c4219450f3e213630460e411b460d42183c2744144413382a2c3a44123c26401e3b26450e460c450d3f1f401d460b411a
        else
          if k < 32 then
            if k < 30 then
              0x4806431d47084120421e48054804470747064803421d48024801480047044512323447033e26470247014700392d4610411f1e443b29382e460f44163c284319
            else
              if k < 31 then
                0x4a074a063f29470d49083e2a4a054a043f2849074a03480b4a024a014a0049054904480a3d2d490348094902490149003a2d470a4808441947092b3d46144807
              else
                0x4c04451b3d304c0348104c024c014c004b074b06383134354a0b3e2e4b054b04044d490c4b03451a4b024b014b00441e4223480e46174a084518441d49092d3d
          else
            if k < 33 then
              0x4d064e054e0408504b0d4e034d044e024e014e004a0f4d024d014d004c0948124b0c451e3833490f4c0848110b4e47122d424c074c06451c4a0d4b0941294c05
            else
              if k < 34 then
                0x5107510608534e0c4f094523510551044521432b51034d0b5102510151004f0750034d0a5002500150004f054f04481621464f034d084f024f014f0035394d07
              else
                0x500e481b500d4b154d104e0f4c131d49510c4f0e45274f0d510b0e52500c4c1145264917510a481a4b145109164d4f0c500a4d0e46225108481847194c104524
      else
        if k < 41 then
          if k < 38 then
            if k < 36 then
              0x530153005206452a3d3551104131520552041d4a510f52034d13520252015200500f4e114529442d4f104d114a19481d45284f0f510e481c510d4a1822484919
            else
              if k < 37 then
                0x4b1d5409294855055504530a3a39550353095502550155005407540653084c1951123c37540554045306363f54034d165402540154004f14520853034b195302
              else
                0x4b204d1b2c4756075606550c540e1d50540d56055604520f4f185603501756025601560055094d1a540c4d1919534f1755082d454b1e530c4d1855075506530b
          else
            if k < 39 then
              0x53134f1e5510531217562f462d48550f501b53112e46560c4d1f52145213560b4b22541048294e1d511a560a540f550e5609550d501a4d1c5019530f56084925
            else
              if k < 40 then
                0x5702570157004e2254164d23244e541556105514551353163d3f560f53154c253d3d4532511e55113842472d3a3d4d2054145413453134445412560e501d560d
              else
                0x58061d555419521b274d58055804531a512258034d275802580158005022570856134e254c28561257075706065b52195515561157055704274b364457034d24
        else
          if k < 44 then
            if k < 42 then
              0x561844394f294d2a541d531e3e42580c541c294f3247580b3e41403f570e531c570d580a4d2955195809531b512550264d28521d58085616570c521c56155807
            else
              if k < 43 then
                0x5b055b044833155c5b03561b5b025b015b00580f590853205a055a04006059075a0348325a025a015a0059055904561a394459034831590259015900570f551b
              else
                0x5a0e5c0a5d055d045c0955225d033e435d025d015d00590d5b0a453b5a0c5c075c06433f5a0b532454225c055c04590c5a0a5c035b075c025c015c004637561c
          else
            if k < 45 then
              0x5e04522b463c5e035d0c5e025e015e005d0b5c0e57195c0d56214f305d0a453c5a0f5d092b5455255b0e3f435b0d5d082b53590f58155c0b5d075d0653273746
            else
              if k < 46 then
                0x4a355e0c4d33473914625e0b5d0f5b13453e49355b125e0a571d532c5e09522d5b114d325a145a135e0858195d0e532a5d0d5e075e0659145a112f5051305e05
              else
                0x600160005b175f075f065919324f5c165d145f055f04552d5d125f035a175f025f015f005d115e0e3d465e0d56295917542e532f542d5c145c13552b5a165c12
  else
    if k < 70 then
      if k < 58 then
        if k < 52 then
          if k < 49 then
            if k < 48 then
              0x2d57591e5a1c5c1a5d17600a5e13591d60095e1257255f0c5c18364c60085f0b5b19591b2759600760065f0a00655d155f096005600404645a1960035f086002
            else
              0x513561034d3861026101610050355c1d5f104c3a58275c1c5b1e600e5331600d5d1a5e165d195a1f5e1558255b1c38495a1e5d181d61600c5b1b5f0e5a1d600b
          else
            if k < 50 then
              0x6306620a5b22610b6209630563045c204a3f630362086302630163005d1e62076206493f61085f125d1d62056204610761066203315662026201620061041065
            else
              if k < 51 then
                0x650165005d2319645d2264076406630c5928620e3a4c64056404582d601564035b2564026401640063095e1c503a620c5c21582c6308620b5a254f3b5f156307
              else
                0x5a2c640d5e2161146310650a5a2b61126509630f5a2a4d3d5435640c6508592b6018640b5d25650765064446503c640a4b4065056504630d6110650324606502
        else
          if k < 55 then
            if k < 53 then
              0x601f533b464656355e27601e5b2e62165b2d5c2c641063146313650e503f650d5f1f523a61155c2a5b2c631153384f3f54375e245b2b650c6213592d5b2a650b
            else
              if k < 54 then
                0x65130f695d2f65125a306219563863175d2e65115d2d611a621861194b4356375140641464130c69611864125d2c631665105539631564115d2b650f29626117
              else
                0x3956631b6418583466085e2e1369621d3e5366076606651613686417651566056604621b424c66035f266602660166005b30611b046b6022631864160b6a6514
          else
            if k < 56 then
              0x6121641c3a56660e2f62660d6029651a0b6d65195c314e44631f3858136a61206518660c5933563c5735660b5f29631d5a32641a5d30660a621f156866095e2f
            else
              if k < 57 then
                0x651f602d61273e55573a651e3859632263215f2f5a34651d563e61256610651c57395f2d641f660f3b57651b5044641e62214946474841525440641d53416122
              else
                0x5d34680268016800670664245a3552436228670567046520326067036421670267016700464c5c345e316614661329654b46661262275839494864205b346611
      else
        if k < 64 then
          if k < 61 then
            if k < 59 then
              0x573d6a035a396a026a016a006618680a690769066809670c5b364155690569046808661769036524690269016900612b670965235b3568056804405667086803
            else
              if k < 60 then
                0x484b661d6b036a0b6b026b016b00583f67106a0a5b3a661b6a09670f6031680e690c680d6a08186e690b622f5b396a076a06632c690a622e5d356a056a04670d
              else
                0x6b0c6a0f68131e6d6b0b6812395e5f34484d494c6b0a68115d3a6b090872671467136a0e690f6b0808716130661f652a6b076b066810661e40595c3b6b056b04
          else
            if k < 62 then
              0x691662326b0f6a146a133b5e5b3d6a124b4c6624623167175d3c6a115a3f6623681566226b0e2d676b0d69133e5b60346912652f256967166a1063306911652e
            else
              if k < 63 then
                0x64314c4e6628415a6b146b135f383b606b12681a5b406819455755466b116a16691765306a15603566275f365a40671a5c3e671966265c3d54466b1038626625
              else
                0x6b17603b681f662c691c6532504c681e6433662b691b6a1a5d406a19653160396b16681c2c686b156a18671e6038681b246d4f4a5c41671d691a455869196a17
        else
          if k < 67 then
            if k < 65 then
              0x6c0662362e6967246a1f6c056c044d50514e6c033f616c026c016c006b196a1d3e621274425d6a1c2c6a6b186533662d4f4d6a1b691e67203e61435c435b3f5f
            else
              if k < 66 then
                0x6a216d056d04386457466d0368266d026d016d006b1e6c0b5f3e1c7369236a206b1d6c0a623861396c0968245a4465341d7167256c0868231774682268216c07
              else
                0x6b226e096f08700570046536465c70036f067002700170006e076f056f04633a6d096f036e056f026f016f006e036a246e026e016e006d076d066a2369256a22
          else
            if k < 68 then
              0x6d106f0e692c6f0d564b700c6e0e38666e0d700b6a296c146c13564a6b25700a6a28672d70096f0b6e0c6d0e65386d0d70086f0a326869296f09700770066537
            else
              if k < 69 then
                0x879673070106a2e5a476a2d0679700f6d135f435b466d126f106634692f5351465e6f0f01794e56692e643c6e0f700e623e700d6c156a2a326a52512272613f
              else
                0x28736c1b6f156d176e163c676b2d6e1529717014701356505d467012643e63404c59643d6b2c70116f136c196d156f126e146e136241475c6e126f1150566240
    else
      if k < 82 then
        if k < 76 then
          if k < 73 then
            if k < 71 then
              0x710a3e676e1971096f18701767336832326e71086442336d6c1f19787107710668316d194e595652710571044d596c1d71033e66710271017100495c6b2f6f16
            else
              if k < 72 then
                0x5357147b5b496f1c6e1d6c232d726c22710e6f1b710d69335e486d1e6e1b485f3969701a6a31701920766243710c6d1c6833663a710b6f1a574e6f196541584c
              else
                0x4a60720572046d22711172035a4c720272017200701f6443693444654862701e6c2653583d6871106f1f701d47625c49710f701c6a33157b57501d786e1e701b
          else
            if k < 74 then
              0x5a4f68376e25720c1d7970227116720b693571155359376e6e24720a5a4e6f2272096d256e2345646e2270207208594e6c286543711472077206307371126f20
            else
              if k < 75 then
                0x72103b6d711a6a377119720f007f614670276a362e74711829766c2d70264d5f027e68396f2770256d28720e7117720d6f266c2c693627756b347024197c6c2b
              else
                0x711e702a73083b6e6b376a3b711d730773066d2d711c72126e2b730573046346711b7303317473027301730070285c506b355e4c6f296d2b2478107d515e6e29
        else
          if k < 79 then
            if k < 77 then
              0x3672730e426a730d5f4b127e71206a3c6b3a702e0d80702d673e6f2f3a6f730c5c54555c6e2f730b6b396f2d7215702c6e2e730a6e2d711f7309702b4f625c52
            else
              if k < 78 then
                0x6a3e52606c336a3d71256f30654859566b3c5e526e305f4e731044697124721a693f730f2f76674071235e517122712172186d306c31565a3274683f683e525e
              else
                0x7407740673156c346b3d3e7074057404721f406f74035f50740274017400267b52625c555b5673147313446a6d3173126940712768427030604d73115a567126
          else
            if k < 80 then
              0x75047223466a75037318750275017500740c67436f331b7e740b6449712b7317624b2a7b740a72205d5674092b79614c70316f32466974086a4255606e327316
            else
              if k < 81 then
                0x5663750c7603731c7602760176006647634d731b740f750a7226436f7509644a6e3472255662674475080882426f624e624d75077506731a740d731956617505
              else
                0x760c770277017700760b5f552e7b6f353f71446f760a62517414760972296c3a7412227d575e7608731f750d74116250760776063e716d3566486a4376057604
      else
        if k < 88 then
          if k < 85 then
            if k < 83 then
              0x7132770b760f6f395c5b75147513770a7417751277096d3a377673235b5c751177084969760e6f37760d770777066d3974166f365a5c77057704703575107703
            else
              if k < 84 then
                0x73287517741b65527614761364546c3f7612486c257f703b6453703a7611770e5d5c770d7327674675156f3b74196f3a732670396e3b68456e3a770c41725860
              else
                0x7617771477136d3f6d3e77126947732b6848664c6c417711287f751a5e5b751976166255741e76156554437375186f3c741d72307710267f741c6a454273770f
          else
            if k < 86 then
              0x74243e75780578040483703f78036455780278017800751e761a771676196f3f7715751d664d732e6e3f76187231635674205e5d5d5e751b62574f686b455c5f
            else
              if k < 87 then
                0x6557752275216458780c761f6259605c780b771a761e77196f427040780a3f75761d780977184c6d761c6555742578085f5b4374761b5f5a7807780672334f6a
              else
                0x76227810771f674c75272282780f771e5e625269752641754b6f771d3e7775257620771c2e7f74295e614e6d780e771b780d75242d80377b713b6849713a7523
        else
          if k < 91 then
            if k < 89 then
              0x6b496a4a506e7627625b5569742f72377814781373336d44781277207625615a2981605e78115f5f5469684c684b4e6e76247332742c723564594c6f76236a49
            else
              if k < 90 then
                0x772766566b4a5c647817752e7726752d357d723b506f7725198370446061684f694e76285f62752c78167724713f78156a4b752b713d77236e44772277214e6f
              else
                0x6b4e6d453f7a347f762e6852762d73357729337f6753723c4a73625e77286c46781a6a4f781971423f79615e66575c65762b7818645b526d762a68507430752f
          else
            if k < 92 then
              0x6b50772e5768772d723e526f6162723d546e781f73386d464c726f45781e772c4179407b74327337781d772b68547530781c772a357f743168536c47781b6a50
            else
              if k < 93 then
                0x7242556f7823655f78227821724158696b5201846e477532626370466d485c67546f655e4d72377e7820733b7630733a6a546d476361772f6e46566d6a536360
              else
                0x782722834c7476325f65517378266561586a70485e66782577306462437b3780733c4b746b546f4870477824457871446e48

private def witPair (n : ℕ) : ℕ := (witWord (n / 32) >>> (16 * (n % 32))) % 65536

private def checkRow (n : ℕ) : Bool :=
  let w := witPair n
  let i := w % 256
  let j := w / 256
  decide (i < 133 ∧ j < 121 ∧ plusVal i + minusVal j = 2 * n)

private def checkRowBlock (start len : ℕ) : Bool :=
  (List.range len).all (fun k => checkRow (start + k))

private def rowCheck0 : PLift (checkRowBlock 3 300 = true) := ⟨by decide +kernel⟩
private def rowCheck1 : PLift (checkRowBlock 303 300 = true) := ⟨by decide +kernel⟩
private def rowCheck2 : PLift (checkRowBlock 603 300 = true) := ⟨by decide +kernel⟩
private def rowCheck3 : PLift (checkRowBlock 903 300 = true) := ⟨by decide +kernel⟩
private def rowCheck4 : PLift (checkRowBlock 1203 300 = true) := ⟨by decide +kernel⟩
private def rowCheck5 : PLift (checkRowBlock 1503 300 = true) := ⟨by decide +kernel⟩
private def rowCheck6 : PLift (checkRowBlock 1803 300 = true) := ⟨by decide +kernel⟩
private def rowCheck7 : PLift (checkRowBlock 2103 300 = true) := ⟨by decide +kernel⟩
private def rowCheck8 : PLift (checkRowBlock 2403 300 = true) := ⟨by decide +kernel⟩
private def rowCheck9 : PLift (checkRowBlock 2703 298 = true) := ⟨by decide +kernel⟩

private theorem checkRowBlock_at {start len n : ℕ}
    (hb : checkRowBlock start len = true) (hlo : start ≤ n) (hhi : n < start + len) :
    checkRow n = true := by
  have h := List.all_eq_true.mp hb (n - start) (List.mem_range.mpr (by omega))
  rwa [show start + (n - start) = n by omega] at h

private theorem row_ok {n : ℕ} (h1 : 2 < n) (h2 : n ≤ 3000) : checkRow n = true := by
  if h0 : n < 303 then
    exact checkRowBlock_at rowCheck0.down (by omega) h0
  else
  if h1 : n < 603 then
    exact checkRowBlock_at rowCheck1.down (by omega) h1
  else
  if h2 : n < 903 then
    exact checkRowBlock_at rowCheck2.down (by omega) h2
  else
  if h3 : n < 1203 then
    exact checkRowBlock_at rowCheck3.down (by omega) h3
  else
  if h4 : n < 1503 then
    exact checkRowBlock_at rowCheck4.down (by omega) h4
  else
  if h5 : n < 1803 then
    exact checkRowBlock_at rowCheck5.down (by omega) h5
  else
  if h6 : n < 2103 then
    exact checkRowBlock_at rowCheck6.down (by omega) h6
  else
  if h7 : n < 2403 then
    exact checkRowBlock_at rowCheck7.down (by omega) h7
  else
  if h8 : n < 2703 then
    exact checkRowBlock_at rowCheck8.down (by omega) h8
  else
  exact checkRowBlock_at rowCheck9.down (by omega) (by omega)

theorem h1 : OMA.R_oeis_a209320_R1.H1 := by
  intro n h1 h2
  have hr := of_decide_eq_true (row_ok h1 h2)
  obtain ⟨hi, hj, hsum⟩ := hr
  obtain ⟨hp, hpp⟩ := plusVal_ok hi
  obtain ⟨hq, hqm⟩ := minusVal_ok hj
  exact ⟨plusVal (witPair n % 256), minusVal (witPair n / 256), hsum, hp, hq, hpp, hqm⟩

end A209320H1

theorem OMA.solution : OMA.R_oeis_a209320_R1.H1 := by
  exact A209320H1.h1
