import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1
import Mathlib

namespace Erdos1052R4DivH1

open scoped Classical

private theorem solve_H1 : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1.H1 := by
  intro n a hn ha_dvd ha_not
  by_contra hnone
  push Not at hnone
  apply ha_not
  set F : Finset ℕ := n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r)
  set M : ℕ := ∏ r ∈ F, r ^ n.factorization r
  have ha_ne : a ≠ 0 := by
    intro h0
    subst h0
    have := zero_dvd_iff.mp ha_dvd
    omega
  have hM_ne : M ≠ 0 := by
    dsimp only [M]
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    exact pow_ne_zero _ hr_prime.ne_zero
  have h2M_ne : 2 * M ≠ 0 := mul_ne_zero (by norm_num) hM_ne
  rw [← Nat.factorization_le_iff_dvd ha_ne h2M_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hpa : p ∣ a
    · have hle_2n : a.factorization p ≤ (2 * n).factorization p :=
        (Nat.factorization_le_iff_dvd ha_ne (mul_ne_zero (by norm_num) hn)).mpr ha_dvd p
      have hfac_M : M.factorization p = if p ∈ F then n.factorization p else 0 := by
        dsimp only [M]
        rw [Nat.factorization_prod (fun r hr =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero)]
        rw [Finsupp.finset_sum_apply]
        by_cases hpF : p ∈ F
        · rw [if_pos hpF, Finset.sum_eq_single p]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
          · intro r hr hrp
            have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              hr_prime.factorization, Finsupp.single_eq_of_ne hrp.symm, mul_zero]
          · intro h; exact absurd hpF h
        · rw [if_neg hpF]
          refine Finset.sum_eq_zero (fun r hr => ?_)
          have hrp : r ≠ p := fun h => hpF (h ▸ hr)
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hr_prime.factorization, Finsupp.single_eq_of_ne hrp.symm, mul_zero]
      rw [Nat.factorization_mul (by norm_num) hM_ne, Finsupp.add_apply, hfac_M]
      rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply] at hle_2n
      by_cases hp2 : p = 2
      · subst hp2
        by_cases h2n : 2 ∣ n
        · have h2F : 2 ∈ F := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn⟩, Or.inl rfl⟩
          rw [if_pos h2F]
          exact hle_2n
        · have h0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2n
          rw [h0] at hle_2n
          split_ifs <;> omega
      · have hpn : p ∣ n := by
          have hp2n : p ∣ 2 * n := dvd_trans hpa ha_dvd
          rcases hp.dvd_mul.mp hp2n with h2 | hpn
          · exfalso
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
          · exact hpn
        have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
        have hfac_pos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn hpn
        have hfac_ne1 : n.factorization p ≠ 1 := fun h1 => hnone p hp_mem hp2 h1 hpa
        have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp_mem, Or.inr (by omega)⟩
        rw [if_pos hpF]
        exact hle_2n
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime a hp]
    exact Nat.zero_le _

end Erdos1052R4DivH1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1.H1 :=
  Erdos1052R4DivH1.solve_H1
