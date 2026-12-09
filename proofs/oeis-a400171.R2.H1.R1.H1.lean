import OMAReductions.R_oeis_a400171_R2_H1_R1

namespace OMA.F1A400171

open OMA.S_oeis_a400171

theorem AD_pp (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    arithmeticDerivative (p ^ e) = e * p ^ (e - 1) := by
  unfold arithmeticDerivative
  rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]
  congr 1
  rw [show p ^ e / p = p ^ e / p ^ 1 by rw [pow_one], Nat.pow_div he hp.pos]

theorem PL_pp (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    primorialLog (p ^ e) = e * primorial (p - 1) := by
  unfold primorialLog
  rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

/-- For `k = p^e` the criterion reads `primorial (p-1) ∣ p^(e-1)`; an odd `p` puts `2` on the
left, so `p = 2`, and `e < p` forces `k = 2`. -/
theorem H1_holds : OMA.R_oeis_a400171_R2_H1_R1.H1 := by
  intro k hk hcap hd hpp
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
  have hep : e < p := by
    by_contra h
    push Not at h
    exact hcap p hp (Nat.pow_dvd_pow p h)
  rw [AD_pp p e hp he, PL_pp p e hp he] at hd
  have hd' : primorial (p - 1) ∣ p ^ (e - 1) := (Nat.mul_dvd_mul_iff_left he).mp hd
  have hp2 : p = 2 := by
    by_contra hne
    have h2p : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hne)
    have h2 : 2 ∣ primorial (p - 1) := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_two⟩
    have h3 := Nat.prime_two.dvd_of_dvd_pow (h2.trans hd')
    have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h3
    omega
  subst hp2
  have he1 : e = 1 := by omega
  subst he1
  refine ⟨by decide, ?_, Nat.prime_two.squarefree⟩
  rw [AD_pp 2 1 Nat.prime_two he, PL_pp 2 1 Nat.prime_two he]
  decide

end OMA.F1A400171

theorem OMA.solution : OMA.R_oeis_a400171_R2_H1_R1.H1 := OMA.F1A400171.H1_holds
