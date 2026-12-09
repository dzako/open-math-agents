import OMAStatements.S_oeis_a224217

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hb
  by_contra hne
  have h2 : b % 2 = 1 ∨ b % 3 = 0 ∨ b % 3 = 2 := by omega
  rcases h2 with h | h | h
  · have : 2 ∣ b ^ 2 + 4 * b + 9 := by
      have : b % 2 = 1 := h
      have : (b ^ 2 + 4 * b + 9) % 2 = 0 := by
        simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]
      omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).mp this
    nlinarith
  · have : 3 ∣ b ^ 2 + 4 * b + 9 := by
      have : (b ^ 2 + 4 * b + 9) % 3 = 0 := by
        simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]
      omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp this
    nlinarith
  · have : 3 ∣ b ^ 2 + 4 * b + 9 := by
      have : (b ^ 2 + 4 * b + 9) % 3 = 0 := by
        simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]
      omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp this
    nlinarith
