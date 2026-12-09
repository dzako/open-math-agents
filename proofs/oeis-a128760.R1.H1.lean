import OMAReductions.R_oeis_a128760_R1

namespace OMA.P_oeis_a128760_R1_H1

private lemma pow_mod_periodic {a m d : ℕ} (hper : a ^ d % m = 1 % m) (n : ℕ) :
    a ^ n % m = a ^ (n % d) % m := by
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hper]
  have h1 : (1 % m) ^ (n / d) % m = 1 % m := by
    rw [← Nat.pow_mod, one_pow]
  rw [h1, ← Nat.mul_mod, one_mul]

private lemma pow2_eq_pow3_sub_one {k m : ℕ} (hk : 3 ≤ k) (h : 2 ^ k = 3 ^ (2 * m) - 1) :
    m = 1 := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    simp at h
  have h3m_ge : 3 ≤ 3 ^ m := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm_pos
  have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ k := by
    have h1 : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
    have hsq : (3 ^ m - 1) * (3 ^ m + 1) + 1 = 3 ^ (2 * m) := by
      have hmul : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [two_mul, pow_add]
      rw [hmul]
      zify [show 1 ≤ 3 ^ m by omega]
      ring
    omega
  have hdvd1 : 3 ^ m - 1 ∣ 2 ^ k := ⟨3 ^ m + 1, hfac.symm⟩
  have hdvd2 : 3 ^ m + 1 ∣ 2 ^ k := ⟨3 ^ m - 1, by rw [mul_comm]; exact hfac.symm⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  have hab : a < b := by
    by_contra hle
    have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ha1 : a ≤ 1 := by
    by_contra h2
    have h4a : 4 ∣ 2 ^ a := by
      have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have h4b : 4 ∣ 2 ^ b := by
      have : 2 ^ 2 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have hdiff : 2 ^ b - 2 ^ a = 2 := by omega
    have h42 : 4 ∣ 2 := by
      rw [← hdiff]
      exact Nat.dvd_sub h4b h4a
    exact (by decide : ¬ 4 ∣ 2) h42
  have ha_eq : a = 1 := by
    by_contra hne
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha
    omega
  rw [ha_eq, pow_one] at ha
  have h3m : 3 ^ m = 3 := by omega
  have h3m' : 3 ^ m = 3 ^ 1 := by simpa using h3m
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) h3m'

lemma main_wlog {k j l : ℕ} (hk : 3 ≤ k) (hj : j % 2 = 0) (hl : l % 2 = 0) (hjl : j ≤ l)
    (heq : 2 + 2 ^ k = 3 ^ j + 3 ^ l) : 3 ^ j + 3 ^ l ≤ 18 := by
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨m, rfl⟩ : ∃ m, l = 2 * m := ⟨l / 2, by omega⟩
    have h2k : 2 ^ k = 3 ^ (2 * m) - 1 := by
      have : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
      omega
    have hm1 := pow2_eq_pow3_sub_one hk h2k
    subst hm1
    norm_num
  · have hj2 : 2 ≤ j := by omega
    by_cases hjeq2 : j = 2
    · subst hjeq2
      by_cases hl2 : l = 2
      · subst hl2; norm_num
      · have hl4 : 4 ≤ l := by omega
        have h3l_ge : 81 ≤ 3 ^ l := by
          calc 81 = 3 ^ 4 := by decide
            _ ≤ 3 ^ l := Nat.pow_le_pow_right (by decide) hl4
        have hk5 : 5 ≤ k := by
          by_contra hk4
          have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
          norm_num at this heq
          omega
        have h2k_eq : 2 ^ k = 7 + 3 ^ l := by norm_num at heq; omega
        have hmod32 : (7 + 3 ^ l) % 32 = 0 := by
          rw [← h2k_eq]
          have hd : 32 ∣ 2 ^ k := by
            have : 2 ^ 5 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk5
            simpa using this
          exact Nat.mod_eq_zero_of_dvd hd
        have hl8 : l % 8 = 6 := by
          rw [Nat.add_mod, pow_mod_periodic (a := 3) (m := 32) (d := 8) (by decide) l] at hmod32
          have h8 : ∀ r : Fin 8, (7 % 32 + 3 ^ r.val % 32) % 32 = 0 → r.val = 6 := by decide
          exact h8 ⟨l % 8, Nat.mod_lt l (by decide)⟩ hmod32
        have hmod27 : 2 ^ k % 27 = 7 := by
          rw [h2k_eq, Nat.add_mod]
          have hd : 27 ∣ 3 ^ l := by
            have : 3 ^ 3 ∣ 3 ^ l := Nat.pow_dvd_pow 3 (by omega)
            simpa using this
          rw [Nat.mod_eq_zero_of_dvd hd]
        have hk18 : k % 18 = 16 := by
          rw [pow_mod_periodic (a := 2) (m := 27) (d := 18) (by decide) k] at hmod27
          have h18 : ∀ r : Fin 18, 2 ^ r.val % 27 = 7 → r.val = 16 := by decide
          exact h18 ⟨k % 18, Nat.mod_lt k (by decide)⟩ hmod27
        have hk_even : k % 2 = 0 := by omega
        have hmod41 : 2 ^ k % 41 = (7 + 3 ^ l) % 41 := congr_arg (· % 41) h2k_eq
        rw [pow_mod_periodic (a := 2) (m := 41) (d := 20) (by decide) k,
          Nat.add_mod,
          pow_mod_periodic (a := 3) (m := 41) (d := 8) (by decide) l,
          hl8] at hmod41
        have h41 : ∀ r : Fin 20, r.val % 2 = 0 →
            2 ^ r.val % 41 ≠ (7 % 41 + 3 ^ 6 % 41) % 41 := by decide
        exact absurd hmod41 (h41 ⟨k % 20, Nat.mod_lt k (by decide)⟩
          (by dsimp; rw [Nat.mod_mod_of_dvd k (by decide : 2 ∣ 20)]; exact hk_even))
    · have hj4 : 4 ≤ j := by omega
      have hl4 : 4 ≤ l := by omega
      have hmod27 : (2 + 2 ^ k) % 27 = 0 := by
        rw [heq]
        have hd1 : 27 ∣ 3 ^ j := by
          have : 3 ^ 3 ∣ 3 ^ j := Nat.pow_dvd_pow 3 (by omega)
          simpa using this
        have hd2 : 27 ∣ 3 ^ l := by
          have : 3 ^ 3 ∣ 3 ^ l := Nat.pow_dvd_pow 3 (by omega)
          simpa using this
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hd1 hd2)
      have hk18 : k % 18 = 10 := by
        rw [Nat.add_mod, pow_mod_periodic (a := 2) (m := 27) (d := 18) (by decide) k] at hmod27
        have h18 : ∀ r : Fin 18, (2 % 27 + 2 ^ r.val % 27) % 27 = 0 → r.val = 10 := by decide
        exact h18 ⟨k % 18, Nat.mod_lt k (by decide)⟩ hmod27
      have hmod19 : (2 + 2 ^ k) % 19 = (3 ^ j + 3 ^ l) % 19 := congr_arg (· % 19) heq
      rw [Nat.add_mod,
        pow_mod_periodic (a := 2) (m := 19) (d := 18) (by decide) k,
        hk18,
        Nat.add_mod (3 ^ j) (3 ^ l) 19,
        pow_mod_periodic (a := 3) (m := 19) (d := 18) (by decide) j,
        pow_mod_periodic (a := 3) (m := 19) (d := 18) (by decide) l] at hmod19
      have h19 : ∀ a b : Fin 18, a.val % 2 = 0 → b.val % 2 = 0 →
          (3 ^ a.val % 19 + 3 ^ b.val % 19) % 19 ≠ (2 % 19 + 2 ^ 10 % 19) % 19 := by decide
      exact absurd hmod19.symm (h19 ⟨j % 18, Nat.mod_lt j (by decide)⟩
        ⟨l % 18, Nat.mod_lt l (by decide)⟩
        (by dsimp; rw [Nat.mod_mod_of_dvd j (by decide : 2 ∣ 18)]; exact hj)
        (by dsimp; rw [Nat.mod_mod_of_dvd l (by decide : 2 ∣ 18)]; exact hl))

end OMA.P_oeis_a128760_R1_H1

theorem OMA.solution : OMA.R_oeis_a128760_R1.H1 := by
  refine ⟨18, fun k j l hk hj hl heq => ?_⟩
  rcases le_total j l with hjl | hlj
  · exact OMA.P_oeis_a128760_R1_H1.main_wlog hk hj hl hjl heq
  · rw [add_comm (3 ^ j) (3 ^ l)] at heq ⊢
    exact OMA.P_oeis_a128760_R1_H1.main_wlog hk hl hj hlj heq
