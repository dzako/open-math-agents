import OMAReductions.R_oeis_a275598_R1

theorem OMA.solution : OMA.R_oeis_a275598_R1.H4 := by
  intro q a b u hq hq3 hu hu2 ha hb h
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
  have hn : q - 1 = 2 * t := by omega
  rw [hn] at h
  have ht1 : 1 ≤ t := by omega
  have hu3 : 3 ≤ u := by
    have := hu.two_le
    omega
  rcases (by omega : b = 1 ∨ 2 ≤ b) with hb1 | hb2
  · subst hb1
    have h1 : 3 ^ (2 * t) ≤ u ^ (2 * t) := Nat.pow_le_pow_left hu3 (2 * t)
    have h2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h3 : 2 * 3 ^ (2 * t) ≤ 2 ^ a * u ^ (2 * t) := Nat.mul_le_mul h2 h1
    rw [pow_one] at h
    omega
  · rcases (by omega : a = 1 ∨ 2 ≤ a) with ha1 | ha2
    · subst ha1
      rw [pow_one] at h
      have h3 : 3 ∣ 2 ^ b * 3 ^ (2 * t) :=
        Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
      have hsq : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod]
        rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with hr | hr | hr <;>
          rw [hr] <;> norm_num
      have hmod : u ^ (2 * t) % 3 = 0 ∨ u ^ (2 * t) % 3 = 1 := by
        rw [pow_mul, Nat.pow_mod]
        rcases hsq with hs | hs
        · left
          rw [hs, zero_pow (by omega)]
          all_goals norm_num
        · right
          rw [hs, one_pow]
          all_goals norm_num
      omega
    · have e4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      have h4a : 4 ∣ 2 ^ a * u ^ (2 * t) := by
        rw [e4]
        exact Dvd.dvd.mul_right (pow_dvd_pow 2 ha2) _
      have h4b : 4 ∣ 2 ^ b * 3 ^ (2 * t) := by
        rw [e4]
        exact Dvd.dvd.mul_right (pow_dvd_pow 2 hb2) _
      omega
