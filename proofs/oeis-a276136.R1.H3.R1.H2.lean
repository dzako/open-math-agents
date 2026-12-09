import OMAReductions.R_oeis_a276136_R1_H3_R1

namespace OMA.A276136H2

theorem dvd_of_mod (p d r c k : ℕ) (hp : 1 < p) (hk : k % d = r) (hpow : 2 ^ d % p = 1)
    (hres : (c * 2 ^ r + 1) % p = 0) : p ∣ c * 2 ^ k + 1 := by
  have hk' : k = d * (k / d) + r := by rw [← hk]; exact (Nat.div_add_mod k d).symm
  have h1 : 2 ^ d ≡ 1 [MOD p] := by
    unfold Nat.ModEq
    rw [hpow, Nat.mod_eq_of_lt hp]
  have h2 : (2 ^ d) ^ (k / d) ≡ 1 [MOD p] := by
    have := h1.pow (k / d)
    rwa [one_pow] at this
  have h3 : c * 2 ^ k + 1 ≡ c * 2 ^ r + 1 [MOD p] := by
    have h4 := ((h2.mul_right (2 ^ r)).mul_left c).add_right 1
    rw [one_mul] at h4
    rw [hk', pow_add, pow_mul]
    exact h4
  have h5 : c * 2 ^ r + 1 ≡ 0 [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.zero_mod]
    exact hres
  exact (Nat.modEq_zero_iff_dvd).mp (h3.trans h5)

theorem not_prime_of (N p : ℕ) (hN : N.Prime) (hd : p ∣ N) (hp : 1 < p) (hlt : p < N) : False := by
  rcases hN.eq_one_or_self_of_dvd p hd with h | h <;> omega

end OMA.A276136H2

open OMA.A276136H2 in
theorem OMA.solution : OMA.R_oeis_a276136_R1_H3_R1.H2 := by
  intro k hk hcls hpq
  obtain ⟨h1, h2⟩ := hpq
  have e1 : 4 * (3 * 2 ^ k) + 1 = 12 * 2 ^ k + 1 := by ring
  have e2 : 2 * (3 * 2 ^ k) + 1 = 6 * 2 ^ k + 1 := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hbig : 30 < 2 ^ k :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  rcases hcls with h | h | h | h | h | h | h | h | h | h
  · exact not_prime_of _ 5 h2 (dvd_of_mod 5 4 2 6 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 5 h1 (dvd_of_mod 5 4 1 12 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 7 h2 (dvd_of_mod 7 3 0 6 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 7 h1 (dvd_of_mod 7 3 2 12 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 11 h2 (dvd_of_mod 11 10 6 6 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 11 h1 (dvd_of_mod 11 10 5 12 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 19 h2 (dvd_of_mod 19 18 13 6 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 19 h1 (dvd_of_mod 19 18 12 12 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 29 h2 (dvd_of_mod 29 28 8 6 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
  · exact not_prime_of _ 29 h1 (dvd_of_mod 29 28 7 12 k (by norm_num) h (by norm_num) (by norm_num))
      (by norm_num) (by omega)
