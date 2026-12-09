import OMAStatements.S_mo_499779

-- Problem: MO 499779 (5³ + 3 = 2⁷, and the only primes dividing either side are 2 and 5)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_499779.main := by
  constructor
  · norm_num
  · intro p hp h
    rcases h with h | h
    · have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime Nat.prime_five).mp hp5 with h1 | h5
      · rw [h1] at hp
        exact absurd hp Nat.not_prime_one
      · exact Or.inr h5
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
      · rw [h1] at hp
        exact absurd hp Nat.not_prime_one
      · exact Or.inl h2
