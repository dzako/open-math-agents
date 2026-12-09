import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H2_R2
import Mathlib

open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H2_R2.H1 := by
  intro c a S hc ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : 2 ^ a * c ≠ 0 := by positivity
  have hu0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hT0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hP0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hP2 : ¬ 2 ∣ (∏ p ∈ S, p) := by
    intro h
    obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    have hpp := (hS p hp).1
    have : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2).symm
    subst this
    exact (hS 2 hp).2 (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hP : (∏ p ∈ S, p).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hP2
  have h2c : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, ← Nat.not_odd_iff_even, not_not])
  have hk : (2 * (2 ^ a * c)).factorization 2 = a + 1 := by
    have h1 : (2 * (2 ^ a * c)) = 2 ^ (a + 1) * c := by ring
    rw [h1, Nat.factorization_mul (by positivity) hc0]
    simp [h2c, Nat.Prime.factorization_pow Nat.prime_two]
  have h3 := congrArg (fun x => x.factorization 2) heq
  have h4 : ((∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p))).factorization 2 = ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization 2 := h3
  rw [Nat.factorization_mul hu0 hT0, Nat.factorization_mul (by positivity) hP0] at h4
  simp only [Finsupp.add_apply] at h4
  rw [hk, hP] at h4
  omega
