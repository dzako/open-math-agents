import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k d hk hd S hS
  by_cases hSe : S = ∅
  · subst hSe; simp
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
    have hdvd : ∀ p ∈ S, p ∣ 2 ^ d - 1 := by
      intro p hp
      obtain ⟨hpP, hord, _⟩ := hS p hp
      have hpow1 : (2 : ZMod p) ^ d = 1 := by
        rw [← hord]; exact pow_orderOf_eq_one (2 : ZMod p)
      have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hzero : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub h2d_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow1, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hprod_dvd : ∏ p ∈ S, p ∣ 2 ^ d - 1 :=
      Finset.prod_primes_dvd (2 ^ d - 1) (fun p hp => (hS p hp).1.prime) hdvd
    have h2d_gt1 : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by norm_num)
    have hprod_lt : ∏ p ∈ S, p < 2 ^ d := by
      have hle := Nat.le_of_dvd (by omega : 0 < 2 ^ d - 1) hprod_dvd
      omega
    have hprod_strict : (2 ^ d) ^ S.card < ∏ p ∈ S, p ^ k := by
      obtain ⟨p₀, hp₀⟩ := hSne
      have h1 : ∏ p ∈ S.erase p₀, (2 ^ d) ≤ ∏ p ∈ S.erase p₀, p ^ k :=
        Finset.prod_le_prod' (fun p hp => (hS p (Finset.mem_of_mem_erase hp)).2.2.le)
      have hpos : 0 < ∏ p ∈ S.erase p₀, (2 ^ d) := Finset.prod_pos (fun _ _ => Nat.pow_pos (by norm_num))
      have h2 := Nat.mul_lt_mul_of_lt_of_le' (hS p₀ hp₀).2.2 h1 hpos
      have hL : ∏ _p ∈ S, (2 ^ d) = (2 ^ d) ^ S.card := by simp
      rw [← hL, ← Finset.prod_erase_mul S (fun _ => 2 ^ d) hp₀, ← Finset.prod_erase_mul S (fun p => p ^ k) hp₀]
      linarith
    have hpow_lt : (2 ^ d) ^ S.card < (2 ^ d) ^ k := by
      calc (2 ^ d) ^ S.card
          < ∏ p ∈ S, p ^ k := hprod_strict
        _ = (∏ p ∈ S, p) ^ k := by rw [Finset.prod_pow]
        _ < (2 ^ d) ^ k := Nat.pow_lt_pow_left hprod_lt hk.ne'
    have hlt : S.card < k := (Nat.pow_lt_pow_iff_right h2d_gt1).mp hpow_lt
    omega
