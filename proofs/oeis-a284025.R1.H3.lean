import OMAReductions.R_oeis_a284025_R1
import Mathlib

/-!
# Finite initialization for Rule 782 (oeis-a284025.R1.H3)

Certifies the Rule 782 trajectory on the first quadrant `0 <= x, y <= 32` for `0 <= t <= 32`,
verifies the required cells at generation `t = 22`, extracts `a 0 .. a 32`, and matches
the 33 low-degree coefficients of the generating-function product.
-/

open OMA.S_oeis_a284025 Finset PowerSeries

private lemma abs_shift (u v : ℤ) (hl : u - 1 ≤ v) (hr : v ≤ u + 1) :
    |u| ≤ |v| + 1 := by
  have hv1 := le_abs_self v
  have hv2 := neg_le_abs v
  exact abs_le.mpr ⟨by omega, by omega⟩

private lemma rule782_outside (t : ℕ) (x y : ℤ) (h : (t : ℤ) < |x| + |y|) :
    cell 782 t x y = false := by
  induction t generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    apply decide_eq_false
    rintro ⟨rfl, rfl⟩
    simp at h
  | succ t ih =>
    have axp := abs_shift x (x + 1) (by omega) (by omega)
    have axm := abs_shift x (x - 1) (by omega) (by omega)
    have ayp := abs_shift y (y + 1) (by omega) (by omega)
    have aym := abs_shift y (y - 1) (by omega) (by omega)
    have h0 := ih x y (by omega)
    have h1 := ih (x + 1) y (by omega)
    have h2 := ih (x - 1) y (by omega)
    have h3 := ih x (y + 1) (by omega)
    have h4 := ih x (y - 1) (by omega)
    simp [cell, h0, h1, h2, h3, h4]

private def boardFrames : Array ℕ := #[
    0x1,
    0x200000003,
    0x40000000200000007,
    0x80000000c000000080000000d,
    0x1000000008000000080000000800000019,
    0x200000003000000008000000080000002a0000003b,
    0x400000002000000070000000080000004c0000002e0000007f,
    0x80000000c000000080000000d0000000a0000000e400000086000000d7,
    0x10000000080000000800000008000000090000000f0000000a40000009200000197,
    0x200000003000000008000000080000000a000000090000000d80000008400000290000003bd,
    0x400000002000000070000000080000000c0000000a000000080000000980000048400000290000007ed,
    0x80000000c000000080000000d0000000200000000c0000000a0000000a0000008b000000ea4000008b000000d65,
    0x1000000008000000080000000800000019000000020000000080000000e0000010e0000008e000000ae4000008e000001925,
    0x200000003000000008000000080000002a0000003b0000000a800000008000002040000038400000084800000a4c00002ac800003b8d,
    0x400000002000000070000000080000004c0000002e0000007f0000000b80000044800000204000007c500000084800004e4800002fc800007f99,
    0x80000000c000000080000000d0000000a0000000e400000086000000d7000000a1000000ee0000008a400000d6500000a2480000e4480000874a0000d71b,
    0x10000000080000000800000008000000090000000f0000000a40000009200000096000000e5000000bb0000008e40000092500000f6480000a54c0000934e0001961f,
    0x200000003000000008000000080000000a000000090000000d80000008400000092000000bc000000c700000091000000a640000092500000dc4000008744000291460003be17,
    0x400000002000000070000000080000000c0000000a000000080000000980000008000000096000000a90000009300000095000000b340000086500000994000048344000295420007eb17,
    0x80000000c000000080000000d0000000200000000c0000000a0000000a0000000b0000000a0000000b4000000a90000009100000095000000b1c00000a4500008b940000ea1cc0008b548000d6115,
    0x1000000008000000080000000800000019000000020000000080000000e0000000e0000000e0000000e0000000e4000000ad0000009500000095000000f1c00010e4500008ed50000ae5c80008e55800192111,
    0x200000003000000008000000080000002a0000003b0000000a800000008000000040000000400000004000000048000000c400000087000000970000009700002051c00038447000084750000a47c8002acf7a003b8113,
    0x400000002000000070000000080000004c0000002e0000007f0000000b800000048000000040000000400000005000000158000000c00000008200000092000041960000205080007c442000084240004e5288002fda2e007f8003,
    0x80000000c000000080000000d0000000a0000000e400000086000000d7000000210000000e00000002400000004000000270000003500000004800000082000082920000e316000088528000d646a000a242e000e47aa80087522c00d70001,
    0x10000000080000000800000008000000090000000f0000000a40000009200000196000000250000000b000000024000000540000003700000064000000058000104c2000082920000a6520000895380009343e000f653e000a56af80093522801960001,
    0x200000003000000008000000080000000a000000090000000d80000008400000292000003bc000000a7000000090000000a4000000d40000009d000000e4800020a5800038eca00008a9a0000ac520000a951000093c9e000dc5bc000874a5802915a2a03be0003,
    0x400000002000000070000000080000000c0000000a000000080000000980000048000000296000007e9000000a3000000490000000b4000000840000009d000040f4800020e480007cfce00008a9e0000e9520000a950400082c8a000994e8004834e0802955a6e07eb0003,
    0x80000000c000000080000000d0000000200000000c0000000a0000000a0000008b000000ea0000008b400000d6900000221000000e90000002bc000000a4000080950000e05c800088448000d6d46000228140000e9528000abd0c000a240a008b946800ea1cc8808b55aec0d610001,
    0x1000000008000000080000000800000019000000020000000080000000e0000010e0000008e000000ae0000008e40000192d00000225000000b90000003ec000100a4000081850000a05c80008945800192d42000238140000b9568000eed08010e244a008ec56800ae5c88808e55aa819210001,
    0x200000003000000008000000080000002a0000003b0000000a800000008000002040000038400000084000000a4800002ac400003ba700000aaf00000091000020364000382a4000083250000a2548002ab458003ba542000a98160000b3548020665280384a46a0084454800a474a882acf5aaa3b810003,
    0x400000002000000070000000080000004c0000002e0000007f0000000b80000044800000204000007c400000085000004e5800002f8000007fe200000baa000044910000202340007c2a4000082250004e2548002fa458007fa542000b88160044f35480202252807c4a47a0084154804e534a882fda5aae7f800003,
    0x80000000c000000080000000d0000000a0000000e400000086000000d7000000a1000000ee0000008a400000d6400000a2700000e4d0000087280000d7620000a10a0000eeb900008a2bc000d62a4000a22a5000e425480087a45800d72d4200a1281600ee5b54808aaa5080d66a45a0a2415480e47bca8887525aacd7000001,
    0x10000000080000000800000008000000090000000f0000000a40000009200000096000000e5000000bb0000008e40000092400000f6700000a48000009328000096620000e44a0000baa800008e3ec000923e4000f62a5000a425480092a45800963d4200e5781600ba4f54808eae5080922a44a0f6405480a56aca8893525aa996000001]

private def boardRow (t : ℕ) (x y : ℤ) : Bool :=
  if 32 < |x| ∨ 32 < |y| then false
  else boardFrames[t]!.testBit (33 * x.natAbs + y.natAbs)

private def boardUpdate (t : ℕ) (x y : ℤ) : Bool :=
  (782 : ℕ).testBit ((boardRow t x y).toNat + 2 * (
    (boardRow t (x + 1) y).toNat + (boardRow t (x - 1) y).toNat +
    (boardRow t x (y + 1)).toNat + (boardRow t x (y - 1)).toNat))

private lemma boardRow_neg_x (t : ℕ) (x y : ℤ) : boardRow t (-x) y = boardRow t x y := by
  simp [boardRow]

private lemma boardRow_neg_y (t : ℕ) (x y : ℤ) : boardRow t x (-y) = boardRow t x y := by
  simp [boardRow]

private lemma boardRow_abs (t : ℕ) (x y : ℤ) : boardRow t |x| |y| = boardRow t x y := by
  simp [boardRow, Int.natAbs_abs]

private lemma boardUpdate_neg_x (t : ℕ) (x y : ℤ) : boardUpdate t (-x) y = boardUpdate t x y := by
  unfold boardUpdate
  have h1 : (-x : ℤ) + 1 = -(x - 1) := by omega
  have h2 : (-x : ℤ) - 1 = -(x + 1) := by omega
  rw [h1, h2, boardRow_neg_x, boardRow_neg_x, boardRow_neg_x, boardRow_neg_x, boardRow_neg_x]
  ac_rfl

private lemma boardUpdate_neg_y (t : ℕ) (x y : ℤ) : boardUpdate t x (-y) = boardUpdate t x y := by
  unfold boardUpdate
  have h1 : (-y : ℤ) + 1 = -(y - 1) := by omega
  have h2 : (-y : ℤ) - 1 = -(y + 1) := by omega
  rw [h1, h2, boardRow_neg_y, boardRow_neg_y, boardRow_neg_y, boardRow_neg_y, boardRow_neg_y]
  ac_rfl

private lemma boardUpdate_abs (t : ℕ) (x y : ℤ) : boardUpdate t |x| |y| = boardUpdate t x y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [abs_of_nonneg hx, abs_of_nonneg hy]
  · simp [abs_of_nonneg hx, abs_of_nonpos hy, boardUpdate_neg_y]
  · simp [abs_of_nonpos hx, abs_of_nonneg hy, boardUpdate_neg_x]
  · simp [abs_of_nonpos hx, abs_of_nonpos hy, boardUpdate_neg_x, boardUpdate_neg_y]

private lemma board_check_part (lo hi : ℕ)
    (h : ∀ q ∈ List.range (hi - lo), ∀ (v w : Fin 33),
      boardUpdate (lo + q) v.1 w.1 = boardRow (lo + q + 1) v.1 w.1) :
    ∀ t : ℕ, lo ≤ t → t < hi → ∀ (v w : Fin 33),
      boardUpdate t v.1 w.1 = boardRow (t + 1) v.1 w.1 := by
  intro t ht1 ht2 v w
  have hm : t - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have heq : lo + (t - lo) = t := by omega
  simpa [heq] using h (t - lo) hm v w

private lemma bc0 : ∀ q ∈ List.range (8 - 0), ∀ (v w : Fin 33),
    boardUpdate (0 + q) v.1 w.1 = boardRow (0 + q + 1) v.1 w.1 := by
  decide +kernel

private lemma bc1 : ∀ q ∈ List.range (16 - 8), ∀ (v w : Fin 33),
    boardUpdate (8 + q) v.1 w.1 = boardRow (8 + q + 1) v.1 w.1 := by
  decide +kernel

private lemma bc2 : ∀ q ∈ List.range (24 - 16), ∀ (v w : Fin 33),
    boardUpdate (16 + q) v.1 w.1 = boardRow (16 + q + 1) v.1 w.1 := by
  decide +kernel

private lemma bc3 : ∀ q ∈ List.range (32 - 24), ∀ (v w : Fin 33),
    boardUpdate (24 + q) v.1 w.1 = boardRow (24 + q + 1) v.1 w.1 := by
  decide +kernel

private lemma board_step (t : ℕ) (ht : t < 32) (x y : ℤ) (hx : |x| ≤ 32) (hy : |y| ≤ 32) :
    boardUpdate t x y = boardRow (t + 1) x y := by
  rw [← boardUpdate_abs, ← boardRow_abs]
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hy0 : 0 ≤ |y| := abs_nonneg y
  let v : Fin 33 := ⟨(|x|).toNat, by omega⟩
  let w : Fin 33 := ⟨(|y|).toNat, by omega⟩
  have hv : (v.1 : ℤ) = |x| := by dsimp [v]; omega
  have hw : (w.1 : ℤ) = |y| := by dsimp [w]; omega
  rw [← hv, ← hw]
  rcases (by omega : t < 8 ∨ (8 ≤ t ∧ t < 16) ∨ (16 ≤ t ∧ t < 24) ∨ 24 ≤ t) with h | h | h | h
  · exact board_check_part 0 8 bc0 t (by omega) h v w
  · exact board_check_part 8 16 bc1 t h.1 h.2 v w
  · exact board_check_part 16 24 bc2 t h.1 h.2 v w
  · exact board_check_part 24 32 bc3 t h ht v w

private lemma board_live (t : ℕ) (ht : t ≤ 32) (x y : ℤ) :
    cell 782 t x y = boardRow t x y := by
  induction t generalizing x y with
  | zero =>
    by_cases h0 : x = 0 ∧ y = 0
    · rcases h0 with ⟨rfl, rfl⟩
      decide
    · by_cases hb : 32 < |x| ∨ 32 < |y|
      · have hs : cell 782 0 x y = false := by
          change decide (x = 0 ∧ y = 0) = false
          exact decide_eq_false h0
        rw [hs, boardRow, if_pos hb]
      · have hx0 : 0 ≤ |x| := abs_nonneg x
        have hy0 : 0 ≤ |y| := abs_nonneg y
        have hxy : |x| ≤ 32 ∧ |y| ≤ 32 := ⟨by omega, by omega⟩
        have hs : cell 782 0 x y = false := by
          change decide (x = 0 ∧ y = 0) = false
          exact decide_eq_false h0
        have hb0 : boardRow 0 x y = false := by
          rw [← boardRow_abs]
          let v : Fin 33 := ⟨(|x|).toNat, by omega⟩
          let w : Fin 33 := ⟨(|y|).toNat, by omega⟩
          have hv : (v.1 : ℤ) = |x| := by dsimp [v]; omega
          have hw : (w.1 : ℤ) = |y| := by dsimp [w]; omega
          have hne : v.1 ≠ 0 ∨ w.1 ≠ 0 := by
            rcases eq_or_ne x 0 with rfl | hnx
            · rcases eq_or_ne y 0 with rfl | hny
              · exact (h0 ⟨rfl, rfl⟩).elim
              · right; have : |y| ≠ 0 := abs_ne_zero.mpr hny; omega
            · left; have : |x| ≠ 0 := abs_ne_zero.mpr hnx; omega
          have cert : ∀ (v w : Fin 33), v.1 ≠ 0 ∨ w.1 ≠ 0 → boardRow 0 v.1 w.1 = false := by
            decide +kernel
          simpa [hv, hw] using cert v w hne
        rw [hs, hb0]
  | succ t ih =>
    by_cases hb : 32 < |x| ∨ 32 < |y|
    · have hx0 : 0 ≤ |x| := abs_nonneg x
      have hy0 : 0 ≤ |y| := abs_nonneg y
      have hout : ((t + 1 : ℕ) : ℤ) < |x| + |y| := by omega
      rw [rule782_outside (t + 1) x y hout, boardRow, if_pos hb]
    · have hx : |x| ≤ 32 := by omega
      have hy : |y| ≤ 32 := by omega
      have htl : t ≤ 32 := by omega
      change (782 : ℕ).testBit ((cell 782 t x y).toNat + 2 * (
        (cell 782 t (x + 1) y).toNat + (cell 782 t (x - 1) y).toNat +
        (cell 782 t x (y + 1)).toNat + (cell 782 t x (y - 1)).toNat)) = boardRow (t + 1) x y
      rw [ih htl x y, ih htl (x + 1) y, ih htl (x - 1) y, ih htl x (y + 1), ih htl x (y - 1)]
      exact board_step t (by omega) x y hx hy

private def aTable : Array ℤ := #[1, 11, 111, 1011, 10011, 110111, 1111111, 11101011, 111010011, 1011110111, 10110111111, 101001101011, 1010010010011, 10110001110111, 100110011111111, 1101100011101011, 11111000011010011, 111010000111110111, 1110100011010111111, 10101000100001101011, 100010001000010010011, 1100100010000001110111, 11000000000000011111111, 100000000000000011101011, 1000000000000000011010011, 11000000000000000111110111, 110000000000000011010111111, 1000000000000000100001101011, 10000000000000001000010010011, 110000000000000010000001110111, 1100000000000000000000011111111, 10000000000000000000000011101011, 100000000000000000000000011010011]

private def numList : List ℤ := [1, 1, 101, 1, 1, 101, 101, 990001, 1000000, -99999900, -1000000, -9999010000, -100000000, -100000000, -990100000000, 100990000000000, 999900000000, 9899990100000000, 9999999900000000, -1010000000000000000, -999999010000000000, -1010000000000, -101000099010000000000, -101000000000000, -100010001000000000000, -9900000000000000, -10000000000000000, 1010000000000000000, 1000000000000000000, 0, 101000000000000000000, 0, 100000000000000000000]

private def aList : List ℤ := [1, 11, 111, 1011, 10011, 110111, 1111111, 11101011, 111010011, 1011110111, 10110111111, 101001101011, 1010010010011, 10110001110111, 100110011111111, 1101100011101011, 11111000011010011, 111010000111110111, 1110100011010111111, 10101000100001101011, 100010001000010010011, 1100100010000001110111, 11000000000000011111111, 100000000000000011101011, 1000000000000000011010011, 11000000000000000111110111, 110000000000000011010111111, 1000000000000000100001101011, 10000000000000001000010010011, 110000000000000010000001110111, 1100000000000000000000011111111, 10000000000000000000000011101011, 100000000000000000000000011010011]

private lemma a_board (n : Fin 33) :
    a n.1 = ∑ k ∈ Finset.range (n.1 + 1), if boardRow n.1 (k : ℤ) 0 then (10 : ℤ) ^ (n.1 - k) else 0 := by
  unfold a
  apply Finset.sum_congr rfl
  intro k _
  rw [board_live n.1 (by omega) (k : ℤ) 0]

private lemma board_a_eq : ∀ n : Fin 33,
    (∑ k ∈ Finset.range (n.1 + 1), if boardRow n.1 (k : ℤ) 0 then (10 : ℤ) ^ (n.1 - k) else 0) = aTable[n.1]! := by
  decide +kernel

private lemma a_eq_table (n : ℕ) (hn : n ≤ 32) : a n = aTable[n]! := by
  let m : Fin 33 := ⟨n, by omega⟩
  exact (a_board m).trans (board_a_eq m)

private lemma a_eq_list (n : ℕ) (hn : n ≤ 32) : a n = aList.getD n 0 := by
  have h1 := a_eq_table n hn
  have h2 : ∀ m : Fin 33, aTable[m.1]! = aList.getD m.1 0 := by decide +kernel
  exact h1.trans (h2 ⟨n, by omega⟩)

private lemma gf_int_check : ∀ n : Fin 33,
    aList.getD n.1 0 - 10 * (if 1 ≤ n.1 then aList.getD (n.1 - 1) 0 else 0) +
      100 * (if 2 ≤ n.1 then aList.getD (n.1 - 2) 0 else 0) -
      1000 * (if 3 ≤ n.1 then aList.getD (n.1 - 3) 0 else 0) -
      (if 8 ≤ n.1 then aList.getD (n.1 - 8) 0 else 0) +
      10 * (if 9 ≤ n.1 then aList.getD (n.1 - 9) 0 else 0) -
      100 * (if 10 ≤ n.1 then aList.getD (n.1 - 10) 0 else 0) +
      1000 * (if 11 ≤ n.1 then aList.getD (n.1 - 11) 0 else 0) = numList.getD n.1 0 := by
  decide +kernel

private lemma gap22_check : ∀ k : Fin 9, 2 ≤ k.1 → boardRow 22 k.1 0 = false := by
  decide +kernel

private lemma cell22_1_0 : boardRow 22 1 0 = true := by decide
private lemma cell22_1_1 : boardRow 22 1 1 = true := by decide

private lemma num_eq_sum : (
    100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 +
    1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 -
    100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 -
    1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 +
    9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 +
    100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 -
    100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 +
    1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 +
    101 * X ^ 2 + X + 1 : PowerSeries ℚ) =
    ∑ k ∈ Finset.range 33, C ((numList.getD k 0 : ℤ) : ℚ) * X ^ k := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    numList, List.getD_cons_zero, List.getD_cons_succ]
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one,
    ← map_ofNat (C : ℚ →+* PowerSeries ℚ), map_neg, map_zero, map_one, zero_mul, add_zero]
  ring

private lemma coeff_a_mul_X_pow_mul_C (k n : ℕ) (hn : n ≤ 32) (d : ℤ) :
    coeff n (mk (fun j => (a j : ℚ)) * (X ^ k * C (d : ℚ))) =
      ((if k ≤ n then aList.getD (n - k) 0 else 0 : ℤ) : ℚ) * (d : ℚ) := by
  rw [← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  split_ifs with h
  · rw [a_eq_list (n - k) (by omega)]
  · simp

theorem OMA.solution : OMA.R_oeis_a284025_R1.H3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [board_live 22 (by omega) 1 0]; exact cell22_1_0
  · rw [board_live 22 (by omega) 1 1]; exact cell22_1_1
  · intro k hk1 hk2
    rw [board_live 22 (by omega) (k : ℤ) 0]
    exact gap22_check ⟨k, by omega⟩ hk1
  · dsimp only
    intro n hn
    have hden : ((X - 1 : PowerSeries ℚ) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1)) =
        1 - X ^ 1 * C ((10 : ℤ) : ℚ) + X ^ 2 * C ((100 : ℤ) : ℚ) - X ^ 3 * C ((1000 : ℤ) : ℚ) -
        X ^ 8 * C ((1 : ℤ) : ℚ) + X ^ 9 * C ((10 : ℤ) : ℚ) - X ^ 10 * C ((100 : ℤ) : ℚ) + X ^ 11 * C ((1000 : ℤ) : ℚ) := by
      simp only [Int.cast_ofNat, Int.cast_one, map_ofNat, map_one]
      ring
    rw [hden, num_eq_sum]
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, map_sum, coeff_C_mul, coeff_X_pow]
    simp only [Finset.sum_ite_eq, Finset.mem_range, show n < 33 by omega, if_true, mul_ite, mul_one, mul_zero]
    rw [coeff_mk, a_eq_list n hn]
    rw [coeff_a_mul_X_pow_mul_C 1 n hn 10, coeff_a_mul_X_pow_mul_C 2 n hn 100,
      coeff_a_mul_X_pow_mul_C 3 n hn 1000, coeff_a_mul_X_pow_mul_C 8 n hn 1,
      coeff_a_mul_X_pow_mul_C 9 n hn 10, coeff_a_mul_X_pow_mul_C 10 n hn 100,
      coeff_a_mul_X_pow_mul_C 11 n hn 1000]
    have h0 := congrArg (fun z : ℤ => (z : ℚ)) (gf_int_check ⟨n, by omega⟩)
    push_cast at h0 ⊢
    linarith
