import OMAReductions.R_oeis_a216496_R1_H2_R1

open OMA.S_oeis_a216496

private def smallDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

private theorem small_prime_list : ∀ p : Fin 65, p.val.Prime → p.val ∈ smallDivisors := by
  decide +kernel

private def quickPrime (n : ℕ) : Prop :=
  2 ≤ n ∧ n < 4225 ∧ (smallDivisors.all fun d => n % d != 0 || n == d) = true

private instance (n : ℕ) : Decidable (quickPrime n) := by
  unfold quickPrime
  infer_instance

private theorem quickPrime_sound {n : ℕ} (h : quickPrime n) : n.Prime := by
  obtain ⟨hl,hu,ht⟩ := h
  by_contra hn
  have hb : n.minFac < 65 := by
    by_contra! hh
    have h1 := Nat.pow_le_pow_left hh 2
    have h2 := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    omega
  have hmem := small_prime_list ⟨n.minFac, hb⟩ (Nat.minFac_prime (by omega : n ≠ 1))
  have ht' := List.all_eq_true.mp ht n.minFac hmem
  have hd := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)
  have he : n = n.minFac := by simpa [hd] using ht'
  exact (Nat.not_prime_iff_minFac_lt hl).mp hn |>.ne he.symm

private def validGap (p code : ℕ) : Prop :=
  if code < 100 then 1 < code ∧ code < p ∧ code ∣ p
  else
    let d := code - 100
    0 < d ∧ 3*d < p ∧ quickPrime (p-d) ∧ quickPrime (p-2*d) ∧ quickPrime (p-3*d)

private instance (p code : ℕ) : Decidable (validGap p code) := by
  unfold validGap
  split <;> infer_instance


private def gaps1_0 : Array ℕ := #[13, 5, 124, 190, 11, 19, 5, 280, 250, 250, 106, 5, 130, 7, 112, 11, 5, 130, 23, 232, 7, 5, 130, 17, 19, 286, 5, 7, 118, 292, 166, 5]

set_option maxRecDepth 8000 in
private theorem verify1_0 : ∀ i : Fin 32, validGap (559 + 6*i.val) (gaps1_0[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_1 : Array ℕ := #[160, 148, 7, 346, 5, 11, 118, 13, 17, 5, 160, 19, 250, 286, 5, 29, 7, 142, 136, 5, 13, 238, 232, 7, 5, 17, 178, 11, 196, 5, 7, 268]

set_option maxRecDepth 8000 in
private theorem verify1_1 : ∀ i : Fin 32, validGap (751 + 6*i.val) (gaps1_1[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_2 : Array ℕ := #[23, 13, 5, 31, 130, 7, 11, 5, 154, 130, 17, 190, 5, 184, 13, 112, 256, 5, 214, 7, 310, 250, 5, 23, 118, 142, 7, 5, 11, 220, 130, 310]

set_option maxRecDepth 8000 in
private theorem verify1_2 : ∀ i : Fin 32, validGap (943 + 6*i.val) (gaps1_2[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_3 : Array ℕ := #[5, 7, 31, 130, 19, 5, 154, 11, 7, 29, 5, 334, 17, 142, 23, 5, 310, 220, 11, 286, 5, 13, 7, 19, 256, 5, 340, 148, 190, 7, 5, 184]

set_option maxRecDepth 8000 in
private theorem verify1_3 : ∀ i : Fin 32, validGap (1135 + 6*i.val) (gaps1_3[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_4 : Array ℕ := #[178, 31, 13, 5, 7, 23, 29, 37, 5, 184, 19, 7, 346, 5, 17, 13, 370, 376, 5, 11, 298, 262, 310, 5, 124, 7, 112, 130, 5, 19, 11, 17]

set_option maxRecDepth 8000 in
private theorem verify1_4 : ∀ i : Fin 32, validGap (1327 + 6*i.val) (gaps1_4[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_5 : Array ℕ := #[7, 5, 304, 29, 172, 226, 5, 7, 238, 11, 226, 5, 37, 568, 7, 160, 5, 250, 148, 23, 11, 5, 13, 130, 220, 160, 5, 41, 7, 370, 250, 5]

set_option maxRecDepth 8000 in
private theorem verify1_5 : ∀ i : Fin 32, validGap (1519 + 6*i.val) (gaps1_5[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_6 : Array ℕ := #[29, 17, 400, 7, 5, 394, 250, 130, 106, 5, 7, 118, 130, 220, 5, 274, 13, 7, 17, 5, 154, 11, 19, 43, 5, 184, 310, 142, 106, 5, 31, 7]

set_option maxRecDepth 8000 in
private theorem verify1_6 : ∀ i : Fin 32, validGap (1711 + 6*i.val) (gaps1_6[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_7 : Array ℕ := #[11, 23, 5, 17, 41, 340, 7, 5, 184, 19, 13, 11, 5, 7, 220, 352, 166, 5, 244, 418, 7, 700, 5, 13, 23, 160, 29, 5, 19, 31, 310, 256]

set_option maxRecDepth 8000 in
private theorem verify1_7 : ∀ i : Fin 32, validGap (1903 + 6*i.val) (gaps1_7[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_8 : Array ℕ := #[5, 11, 7, 160, 13, 5, 400, 238, 130, 7, 5, 124, 11, 41, 400, 5, 7, 13, 352, 47, 5, 694, 17, 7, 226, 5, 334, 37, 31, 190, 5, 364]

set_option maxRecDepth 8000 in
private theorem verify1_8 : ∀ i : Fin 32, validGap (2095 + 6*i.val) (gaps1_8[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_9 : Array ℕ := #[508, 280, 11, 5, 130, 7, 23, 17, 5, 130, 658, 13, 7, 5, 130, 208, 190, 106, 5, 7, 29, 19, 41, 5, 11, 148, 7, 31, 5, 23, 328, 190]

set_option maxRecDepth 8000 in
private theorem verify1_9 : ∀ i : Fin 32, validGap (2287 + 6*i.val) (gaps1_9[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_10 : Array ℕ := #[37, 5, 47, 11, 262, 13, 5, 634, 7, 17, 250, 5, 274, 118, 11, 7, 5, 29, 13, 382, 23, 5, 7, 328, 43, 11, 5, 19, 190, 7, 490, 5]

set_option maxRecDepth 8000 in
private theorem verify1_10 : ∀ i : Fin 32, validGap (2479 + 6*i.val) (gaps1_10[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_11 : Array ℕ := #[250, 508, 112, 106, 5, 37, 130, 310, 226, 5, 124, 7, 13, 130, 5, 11, 118, 47, 7, 5, 520, 220, 622, 53, 5, 7, 11, 142, 17, 5, 160, 340]

set_option maxRecDepth 8000 in
private theorem verify1_11 : ∀ i : Fin 32, validGap (2671 + 6*i.val) (gaps1_11[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_12 : Array ℕ := #[7, 19, 5, 43, 190, 11, 13, 5, 41, 220, 37, 29, 5, 17, 7, 202, 11, 5, 184, 13, 19, 7, 5, 184, 31, 23, 436, 5, 7, 220, 17, 346]

set_option maxRecDepth 8000 in
private theorem verify1_12 : ∀ i : Fin 32, validGap (2863 + 6*i.val) (gaps1_12[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_13 : Array ℕ := #[5, 274, 250, 7, 640, 5, 11, 19, 29, 130, 5, 490, 53, 13, 43, 5, 23, 7, 142, 880, 5, 160, 268, 31, 7, 5, 13, 250, 11, 160, 5, 7]

set_option maxRecDepth 8000 in
private theorem verify1_13 : ∀ i : Fin 32, validGap (3055 + 6*i.val) (gaps1_13[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_14 : Array ℕ := #[17, 172, 196, 5, 154, 29, 7, 11, 5, 604, 610, 142, 106, 5, 364, 47, 112, 17, 5, 130, 7, 202, 31, 5, 130, 43, 41, 7, 5, 11, 23, 160]

set_option maxRecDepth 8000 in
private theorem verify1_14 : ∀ i : Fin 32, validGap (3247 + 6*i.val) (gaps1_14[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_15 : Array ℕ := #[19, 5, 7, 370, 292, 250, 5, 59, 11, 7, 520, 5, 430, 400, 13, 256, 5, 280, 178, 11, 130, 5, 214, 7, 112, 37, 5, 13, 148, 250, 7, 5]

set_option maxRecDepth 8000 in
private theorem verify1_15 : ∀ i : Fin 32, validGap (3439 + 6*i.val) (gaps1_15[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_16 : Array ℕ := #[124, 418, 382, 41, 5, 7, 19, 130, 13, 5, 154, 688, 7, 226, 5, 61, 118, 442, 166, 5, 11, 13, 53, 226, 5, 19, 7, 160, 29, 5, 37, 11]

set_option maxRecDepth 8000 in
private theorem verify1_16 : ∀ i : Fin 32, validGap (3631 + 6*i.val) (gaps1_16[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_17 : Array ℕ := #[352, 7, 5, 23, 178, 160, 17, 5, 7, 268, 11, 490, 5, 47, 298, 7, 196, 5, 154, 31, 112, 11, 5, 17, 220, 29, 23, 5, 13, 7, 280, 19]

set_option maxRecDepth 8000 in
private theorem verify1_17 : ∀ i : Fin 32, validGap (3823 + 6*i.val) (gaps1_17[i.val]?.getD 0) := by
  decide +kernel

private def gaps1_18 : Array ℕ := #[5, 274, 160, 37, 7, 5, 460, 280, 17, 13, 5, 7, 61, 250, 280, 5, 364, 23, 7, 136, 5, 41, 11, 562, 256, 5, 43, 178, 47, 59, 5, 124]

set_option maxRecDepth 8000 in
private theorem verify1_18 : ∀ i : Fin 32, validGap (4015 + 6*i.val) (gaps1_18[i.val]?.getD 0) := by
  decide +kernel

private theorem witness1 (i : Fin 590) : ∃ c, validGap (558 + 6*i.val + 1) c := by
  let k := i.val / 32
  let j : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hk : k ≤ 18 := by have := i.isLt; dsimp [k]; omega
  have he : 558 + 6*i.val + 1 = 558 + 192*k + 1 + 6*j.val := by dsimp [k,j]; omega
  rw [he]
  clear he
  interval_cases k
  · exact ⟨_, verify1_0 j⟩
  · exact ⟨_, verify1_1 j⟩
  · exact ⟨_, verify1_2 j⟩
  · exact ⟨_, verify1_3 j⟩
  · exact ⟨_, verify1_4 j⟩
  · exact ⟨_, verify1_5 j⟩
  · exact ⟨_, verify1_6 j⟩
  · exact ⟨_, verify1_7 j⟩
  · exact ⟨_, verify1_8 j⟩
  · exact ⟨_, verify1_9 j⟩
  · exact ⟨_, verify1_10 j⟩
  · exact ⟨_, verify1_11 j⟩
  · exact ⟨_, verify1_12 j⟩
  · exact ⟨_, verify1_13 j⟩
  · exact ⟨_, verify1_14 j⟩
  · exact ⟨_, verify1_15 j⟩
  · exact ⟨_, verify1_16 j⟩
  · exact ⟨_, verify1_17 j⟩
  · exact ⟨_, verify1_18 j⟩

private def gaps5_0 : Array ℕ := #[160, 160, 5, 7, 178, 262, 220, 5, 13, 208, 7, 17, 5, 124, 130, 232, 106, 5, 11, 130, 142, 13, 5, 310, 7, 23, 166, 5, 17, 11, 142, 7]

set_option maxRecDepth 8000 in
private theorem verify5_0 : ∀ i : Fin 32, validGap (563 + 6*i.val) (gaps5_0[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_1 : Array ℕ := #[5, 184, 13, 190, 19, 5, 7, 178, 11, 226, 5, 160, 340, 7, 220, 5, 23, 298, 190, 11, 5, 154, 130, 19, 29, 5, 124, 7, 13, 256, 5, 160]

set_option maxRecDepth 8000 in
private theorem verify5_1 : ∀ i : Fin 32, validGap (755 + 6*i.val) (gaps5_1[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_2 : Array ℕ := #[328, 190, 7, 5, 130, 238, 310, 23, 5, 7, 19, 142, 136, 5, 244, 17, 7, 136, 5, 220, 11, 29, 13, 5, 160, 178, 142, 106, 5, 19, 7, 11]

set_option maxRecDepth 8000 in
private theorem verify5_2 : ∀ i : Fin 32, validGap (947 + 6*i.val) (gaps5_2[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_3 : Array ℕ := #[17, 5, 160, 13, 172, 7, 5, 184, 178, 232, 11, 5, 7, 220, 220, 166, 5, 17, 29, 7, 136, 5, 31, 268, 160, 340, 5, 220, 310, 13, 130, 5]

set_option maxRecDepth 8000 in
private theorem verify5_3 : ∀ i : Fin 32, validGap (1139 + 6*i.val) (gaps5_3[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_4 : Array ℕ := #[11, 7, 17, 19, 5, 184, 190, 190, 7, 5, 13, 11, 23, 316, 5, 7, 238, 172, 310, 5, 244, 31, 7, 13, 5, 154, 160, 142, 106, 5, 310, 37]

set_option maxRecDepth 8000 in
private theorem verify5_4 : ∀ i : Fin 32, validGap (1331 + 6*i.val) (gaps5_4[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_5 : Array ℕ := #[112, 11, 5, 23, 7, 160, 136, 5, 310, 19, 130, 7, 5, 214, 388, 130, 106, 5, 7, 118, 31, 17, 5, 11, 148, 7, 23, 5, 19, 130, 13, 250]

set_option maxRecDepth 8000 in
private theorem verify5_5 : ∀ i : Fin 32, validGap (1523 + 6*i.val) (gaps5_5[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_6 : Array ℕ := #[5, 154, 11, 112, 37, 5, 17, 7, 41, 29, 5, 13, 268, 11, 7, 5, 424, 23, 370, 31, 5, 7, 238, 17, 11, 5, 484, 190, 7, 406, 5, 304]

set_option maxRecDepth 8000 in
private theorem verify5_6 : ∀ i : Fin 32, validGap (1715 + 6*i.val) (gaps5_6[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_7 : Array ℕ := #[310, 112, 19, 5, 310, 13, 29, 226, 5, 37, 7, 142, 256, 5, 11, 490, 190, 7, 5, 43, 220, 19, 526, 5, 7, 11, 352, 646, 5, 274, 340, 7]

set_option maxRecDepth 8000 in
private theorem verify5_7 : ∀ i : Fin 32, validGap (1907 + 6*i.val) (gaps5_7[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_8 : Array ℕ := #[196, 5, 124, 29, 11, 130, 5, 310, 19, 142, 17, 5, 13, 7, 37, 11, 5, 31, 280, 172, 7, 5, 23, 268, 190, 13, 5, 7, 328, 262, 43, 5]

set_option maxRecDepth 8000 in
private theorem verify5_8 : ∀ i : Fin 32, validGap (2099 + 6*i.val) (gaps5_8[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_9 : Array ℕ := #[29, 130, 7, 436, 5, 11, 13, 160, 166, 5, 310, 430, 17, 23, 5, 124, 7, 142, 256, 5, 274, 160, 142, 7, 5, 130, 280, 11, 226, 5, 7, 118]

set_option maxRecDepth 8000 in
private theorem verify5_9 : ∀ i : Fin 32, validGap (2291 + 6*i.val) (gaps5_9[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_10 : Array ℕ := #[13, 19, 5, 41, 23, 7, 11, 5, 604, 43, 202, 256, 5, 13, 17, 31, 256, 5, 274, 7, 19, 166, 5, 190, 37, 310, 7, 5, 11, 208, 232, 17]

set_option maxRecDepth 8000 in
private theorem verify5_10 : ∀ i : Fin 32, validGap (2483 + 6*i.val) (gaps5_10[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_11 : Array ℕ := #[5, 7, 238, 172, 220, 5, 190, 11, 7, 136, 5, 154, 41, 322, 31, 5, 17, 178, 11, 340, 5, 124, 7, 29, 166, 5, 19, 148, 232, 7, 5, 184]

set_option maxRecDepth 8000 in
private theorem verify5_11 : ∀ i : Fin 32, validGap (2675 + 6*i.val) (gaps5_11[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_12 : Array ℕ := #[47, 13, 190, 5, 7, 118, 142, 166, 5, 23, 298, 7, 220, 5, 13, 160, 310, 130, 5, 11, 29, 41, 130, 5, 310, 7, 160, 13, 5, 244, 11, 43]

set_option maxRecDepth 8000 in
private theorem verify5_12 : ∀ i : Fin 32, validGap (2867 + 6*i.val) (gaps5_12[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_13 : Array ℕ := #[7, 5, 37, 17, 142, 190, 5, 7, 13, 11, 430, 5, 31, 268, 7, 47, 5, 29, 340, 19, 11, 5, 364, 23, 220, 310, 5, 310, 7, 53, 41, 5]

set_option maxRecDepth 8000 in
private theorem verify5_13 : ∀ i : Fin 32, validGap (3059 + 6*i.val) (gaps5_13[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_14 : Array ℕ := #[184, 400, 13, 7, 5, 17, 19, 37, 400, 5, 7, 31, 220, 220, 5, 13, 148, 7, 370, 5, 124, 11, 17, 130, 5, 19, 208, 262, 13, 5, 47, 7]

set_option maxRecDepth 8000 in
private theorem verify5_14 : ∀ i : Fin 32, validGap (3251 + 6*i.val) (gaps5_14[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_15 : Array ℕ := #[11, 220, 5, 760, 478, 23, 7, 5, 334, 13, 31, 11, 5, 7, 160, 142, 310, 5, 53, 310, 7, 43, 5, 490, 17, 790, 59, 5, 23, 388, 262, 19]

set_option maxRecDepth 8000 in
private theorem verify5_15 : ∀ i : Fin 32, validGap (3443 + 6*i.val) (gaps5_15[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_16 : Array ℕ := #[5, 11, 7, 13, 166, 5, 310, 520, 29, 7, 5, 184, 11, 47, 490, 5, 7, 37, 19, 23, 5, 190, 148, 7, 286, 5, 17, 550, 142, 13, 5, 220]

set_option maxRecDepth 8000 in
private theorem verify5_16 : ∀ i : Fin 32, validGap (3635 + 6*i.val) (gaps5_16[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_17 : Array ℕ := #[43, 310, 11, 5, 190, 7, 202, 53, 5, 160, 13, 17, 7, 5, 130, 220, 202, 106, 5, 7, 370, 59, 37, 5, 11, 41, 7, 430, 5, 304, 748, 622]

set_option maxRecDepth 8000 in
private theorem verify5_17 : ∀ i : Fin 32, validGap (3827 + 6*i.val) (gaps5_17[i.val]?.getD 0) := by
  decide +kernel

private def gaps5_18 : Array ℕ := #[106, 5, 29, 11, 13, 226, 5, 31, 7, 412, 130, 5, 190, 17, 11, 7, 5, 13, 208, 142, 406, 5, 7, 178, 23, 11, 5, 37, 53, 7, 13, 5]

set_option maxRecDepth 8000 in
private theorem verify5_18 : ∀ i : Fin 32, validGap (4019 + 6*i.val) (gaps5_18[i.val]?.getD 0) := by
  decide +kernel

private theorem witness5 (i : Fin 590) : ∃ c, validGap (558 + 6*i.val + 5) c := by
  let k := i.val / 32
  let j : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hk : k ≤ 18 := by have := i.isLt; dsimp [k]; omega
  have he : 558 + 6*i.val + 5 = 558 + 192*k + 5 + 6*j.val := by dsimp [k,j]; omega
  rw [he]
  clear he
  interval_cases k
  · exact ⟨_, verify5_0 j⟩
  · exact ⟨_, verify5_1 j⟩
  · exact ⟨_, verify5_2 j⟩
  · exact ⟨_, verify5_3 j⟩
  · exact ⟨_, verify5_4 j⟩
  · exact ⟨_, verify5_5 j⟩
  · exact ⟨_, verify5_6 j⟩
  · exact ⟨_, verify5_7 j⟩
  · exact ⟨_, verify5_8 j⟩
  · exact ⟨_, verify5_9 j⟩
  · exact ⟨_, verify5_10 j⟩
  · exact ⟨_, verify5_11 j⟩
  · exact ⟨_, verify5_12 j⟩
  · exact ⟨_, verify5_13 j⟩
  · exact ⟨_, verify5_14 j⟩
  · exact ⟨_, verify5_15 j⟩
  · exact ⟨_, verify5_16 j⟩
  · exact ⟨_, verify5_17 j⟩
  · exact ⟨_, verify5_18 j⟩

theorem OMA.solution : OMA.R_oeis_a216496_R1_H2_R1.H1 := by
  intro p hp hprime
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hp
  have hn (k : ℕ) (hk : k = 2 ∨ k = 3) : p % k ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hprime).mp (Nat.dvd_iff_mod_eq_zero.mpr hz) with h | h <;> omega
  have h2 := hn 2 (Or.inl rfl)
  have h3 := hn 3 (Or.inr rfl)
  have hm2 : p % 6 % 2 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
  have hm3 : p % 6 % 3 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
  have hres : p % 6 = 1 ∨ p % 6 = 5 := by
    let r := p % 6
    have hr : r < 6 := Nat.mod_lt p (by decide)
    change r % 2 ≠ 0 at hm2
    change r % 3 ≠ 0 at hm3
    change r = 1 ∨ r = 5
    interval_cases r <;> simp_all
  let i : Fin 590 := ⟨(p-558)/6, by omega⟩
  have hw : ∃ c, validGap p c := by
    rcases hres with h | h
    · have he : 558 + 6*i.val + 1 = p := by dsimp [i]; omega
      rw [← he]
      exact witness1 i
    · have he : 558 + 6*i.val + 5 = p := by dsimp [i]; omega
      rw [← he]
      exact witness5 i
  obtain ⟨c,hc⟩ := hw
  unfold validGap at hc
  split at hc
  · obtain ⟨hd, hlt, hdvd⟩ := hc
    rcases (Nat.dvd_prime hprime).mp hdvd with h | h <;> omega
  · rcases hc with ⟨hd,hlt,hp1,hp2,hp3⟩
    exact ⟨hprime,c-100,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hlt,quickPrime_sound hp1,quickPrime_sound hp2,quickPrime_sound hp3⟩
