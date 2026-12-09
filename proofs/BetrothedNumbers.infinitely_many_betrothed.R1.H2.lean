import OMAReductions.R_BetrothedNumbers_infinitely_many_betrothed_R1

-- Step BetrothedNumbers.infinitely_many_betrothed.R1.H2: hypothesis H2 of reduction BetrothedNumbers.infinitely_many_betrothed.R1
-- Credit: @circular-reference-101
-- H2 := ∀ A p : ℕ, p.Prime → ¬ p ∣ A → ¬ BetrothedNumbers.IsBetrothed (A * p) (A * p)

namespace BetrothedH2

open ArithmeticFunction

/-- For odd `q`, the geometric sum `1 + q + ... + q ^ n` has the parity of `n + 1`. -/
theorem geom_sum_mod_two (q n : ℕ) (hq : q % 2 = 1) :
    (∑ k ∈ Finset.range (n + 1), q ^ k) % 2 = (n + 1) % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq, one_pow]
    omega

/-- An odd number with odd divisor sum is a perfect square. -/
theorem isSquare_of_odd_sigma : ∀ A : ℕ, A % 2 = 1 → ArithmeticFunction.sigma 1 A % 2 = 1 → IsSquare A := by
  intro A
  induction A using Nat.recOnPosPrimePosCoprime with
  | prime_pow q n hq hn =>
    intro hodd hs
    have hq2 : q % 2 = 1 := by
      rcases Nat.even_or_odd q with he | ho
      · exfalso
        have : 2 ∣ q ^ n := (even_iff_two_dvd.mp he).trans (dvd_pow_self q hn.ne')
        omega
      · exact Nat.odd_iff.mp ho
    rw [sigma_one_apply_prime_pow hq, geom_sum_mod_two q n hq2] at hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + m := ⟨n / 2, by omega⟩
    exact ⟨q ^ m, by rw [pow_add]⟩
  | zero => intro h; simp at h
  | one => intro _ _; exact ⟨1, rfl⟩
  | coprime a b _ _ hab iha ihb =>
    intro hodd hs
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    have ha : a % 2 = 1 := by
      rcases Nat.even_or_odd a with he | ho
      · exfalso
        have : 2 ∣ a * b := (even_iff_two_dvd.mp he).mul_right b
        omega
      · exact Nat.odd_iff.mp ho
    have hb : b % 2 = 1 := by
      rcases Nat.even_or_odd b with he | ho
      · exfalso
        have : 2 ∣ a * b := (even_iff_two_dvd.mp he).mul_left a
        omega
      · exact Nat.odd_iff.mp ho
    have hsa : ArithmeticFunction.sigma 1 a % 2 = 1 := by
      rcases Nat.even_or_odd (ArithmeticFunction.sigma 1 a) with he | ho
      · exfalso
        have : 2 ∣ ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b := (even_iff_two_dvd.mp he).mul_right _
        omega
      · exact Nat.odd_iff.mp ho
    have hsb : ArithmeticFunction.sigma 1 b % 2 = 1 := by
      rcases Nat.even_or_odd (ArithmeticFunction.sigma 1 b) with he | ho
      · exfalso
        have : 2 ∣ ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b := (even_iff_two_dvd.mp he).mul_left _
        omega
      · exact Nat.odd_iff.mp ho
    exact (iha ha hsa).mul (ihb hb hsb)

theorem square_mod_three (A : ℕ) (h : IsSquare A) : A % 3 ≠ 2 := by
  obtain ⟨r, rfl⟩ := h
  rw [Nat.mul_mod]
  have : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (r % 3) <;> norm_num

end BetrothedH2

open BetrothedH2 ArithmeticFunction in
theorem OMA.solution : OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1.H2 := by
  intro A p hp hpA hbet
  have hσ : ArithmeticFunction.sigma 1 (A * p) = A * p + A * p + 1 := hbet.left
  have hcop : Nat.Coprime A p := (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpA)
  have hsp : ArithmeticFunction.sigma 1 p = p + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using this
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsp] at hσ
  rcases hp.eq_two_or_odd with rfl | hpodd
  · -- p = 2: 3 σ(A) = 4 A + 1
    have hA : A % 2 = 1 := by
      rcases Nat.even_or_odd A with he | ho
      · exact absurd (even_iff_two_dvd.mp he) hpA
      · exact Nat.odd_iff.mp ho
    have hsA : ArithmeticFunction.sigma 1 A % 2 = 1 := by omega
    have h3 : A % 3 = 2 := by omega
    exact square_mod_three A (isSquare_of_odd_sigma A hA hsA) h3
  · -- p odd: the left side is even, the right side is odd
    have : (ArithmeticFunction.sigma 1 A * (p + 1)) % 2 = 0 := by
      rw [Nat.mul_mod]; have : (p + 1) % 2 = 0 := by omega
      rw [this]; simp
    omega
