import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R7_H2_R1
import Mathlib

theorem OMA.erdos1052_no_pow3 (a k : ℕ) (ha : 4 ≤ a) (hk : 3 ^ k = 2 ^ a + 1) : False := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  rw [pow_add, pow_mul] at hk
  have h81 : (3 ^ 4) ^ q % 16 = 1 := by rw [Nat.pow_mod]; norm_num
  have h16 : 2 ^ a % 16 = 0 := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 4 := ⟨a - 4, by omega⟩
    rw [pow_add, Nat.mul_mod]; norm_num
  have hmod : ((3 ^ 4) ^ q * 3 ^ r) % 16 = (3 ^ r) % 16 := by
    rw [Nat.mul_mod, h81, one_mul, Nat.mod_mod]
  have h1 : (2 ^ a + 1) % 16 = 1 := by
    generalize 2 ^ a = t at h16 ⊢; omega
  rw [← hk, hmod] at h1
  interval_cases r
  · rw [pow_zero, mul_one] at hk
    have h5 : (3 ^ 4) ^ q % 5 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [hk] at h5
    have h2 : 5 ∣ 2 ^ a := by generalize 2 ^ a = t at h5 ⊢; omega
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h2
    omega
  · norm_num at h1
  · norm_num at h1
  · norm_num at h1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H2_R1.H1 := by
  intro a ha
  by_contra hcon
  have hn0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hfac : (2 ^ a + 1).factorization = Finsupp.single 3 ((2 ^ a + 1).factorization 3) := by
    ext q
    by_cases hq3 : q = 3
    · subst hq3; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hq3)]
      by_contra hne
      have hqmem : q ∈ (2 ^ a + 1).primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      have hqp := Nat.prime_of_mem_primeFactors hqmem
      have hqd := Nat.dvd_of_mem_primeFactors hqmem
      by_cases hq : 3 < q
      · exact hcon ⟨q, hqp, hq, hqd⟩
      · have h23 : q = 2 ∨ q = 3 := by have := hqp.two_le; omega
        rcases h23 with rfl | rfl
        · have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
          have := (Nat.dvd_add_right h2).mp hqd
          omega
        · exact hq3 rfl
  have hk := Nat.eq_pow_of_factorization_eq_single hn0 hfac
  exact OMA.erdos1052_no_pow3 a _ ha hk.symm
