import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R2
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro c a S hc ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc2 : ¬ 2 ∣ c := by simpa [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] using hc
  have hb0 : 2 ^ a * c ≠ 0 := by positivity
  have hP2 : ¬ 2 ∣ ∏ p ∈ S, p := by
    rw [Prime.dvd_finset_prod_iff Nat.prime_two.prime]
    rintro ⟨p, hp, h2⟩
    obtain ⟨hpp, hpn⟩ := hS p hp
    have : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2).symm
    subst this
    exact hpn (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hP0 : ∏ p ∈ S, p ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (hS p hp).1.ne_zero
  have hu0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p _; omega
  have hv0 : (∏ p ∈ S, (1 + p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p _; omega
  have e1 : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hb0) hP0,
      Nat.factorization_mul (by norm_num) hb0,
      Nat.factorization_mul (by positivity) hc0]
    simp [Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hc2,
      Nat.factorization_eq_zero_of_not_dvd hP2]
    omega
  have e2 := congrArg (fun m => m.factorization 2) heq
  have e3 : ((∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      ∏ p ∈ S, (1 + p)).factorization 2 =
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 +
      (∏ p ∈ S, (1 + p)).factorization 2 := by
    rw [Nat.factorization_mul hu0 hv0]; rfl
  omega
