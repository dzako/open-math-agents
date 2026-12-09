import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1

theorem OMA.solution :
    OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H1 := by
  intro hcore n q hq hqn hdvd
  have hE : EuclidNumbers.Euclid n = 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := rfl
  rw [hE] at hdvd
  have hq2_le : q ^ 2 ≤ 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
    Nat.le_of_dvd (by positivity) hdvd
  by_cases hn6 : 6 ≤ n
  · apply hcore n q hn6 hq hqn hq2_le
    have hzero : ((1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i : ℕ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  · have hlt : n < 6 := by omega
    have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have hp1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
    have hp2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
    have hp3 : Nat.nth Nat.Prime 3 = 7 := by
      have : Nat.count Nat.Prime 7 = 3 := by decide
      rw [← this, Nat.nth_count (by decide)]
    have hp4 : Nat.nth Nat.Prime 4 = 11 := by
      have : Nat.count Nat.Prime 11 = 4 := by decide
      rw [← this, Nat.nth_count (by decide)]
    have hp5 : Nat.nth Nat.Prime 5 = 13 := by
      have : Nat.count Nat.Prime 13 = 5 := by decide
      rw [← this, Nat.nth_count (by decide)]
    have hprime_not_sq : ∀ p : ℕ, p.Prime → ¬ q ^ 2 ∣ p := by
      intro p hp hdiv
      have hq_dvd : q ∣ p := dvd_trans (dvd_pow_self q (by norm_num)) hdiv
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd
      subst hqp
      have hle := Nat.le_of_dvd hp.pos hdiv
      have h2 := hq.two_le
      nlinarith
    interval_cases n
    · simp only [Finset.range_zero, Finset.prod_empty] at hdvd
      exact hprime_not_sq 2 (by decide) hdvd
    · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, hp0] at hdvd
      exact hprime_not_sq 3 (by decide) hdvd
    · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, hp0, hp1] at hdvd
      exact hprime_not_sq 7 (by decide) hdvd
    · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, hp0, hp1, hp2] at hdvd
      exact hprime_not_sq 31 (by decide) hdvd
    · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, hp0, hp1, hp2, hp3] at hdvd
      exact hprime_not_sq 211 (by norm_num) hdvd
    · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, hp0, hp1, hp2, hp3, hp4] at hdvd
      exact hprime_not_sq 2311 (by norm_num) hdvd
