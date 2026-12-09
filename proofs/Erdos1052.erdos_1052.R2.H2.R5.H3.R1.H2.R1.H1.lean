import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1.H1 := by
  classical
  intro S a c x y hx hc hS hxy hcop
  have hP0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).1.ne_zero)
  have hN0 : 2 ^ a * c * ∏ q ∈ S, q ≠ 0 := by positivity
  have key : ∀ q ∈ S, (2 ^ a * c * ∏ q ∈ S, q).factorization q = 1 := by
    intro q hq
    have hqp := (hS q hq).1
    have hq2 : ¬ q ∣ 2 * c := (hS q hq).2
    have h2 : ¬ q ∣ 2 := fun h => hq2 (h.mul_right c)
    have hc' : ¬ q ∣ c := fun h => hq2 (h.mul_left 2)
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hc.ne',
      Nat.factorization_prod (fun r hr => (hS r hr).1.ne_zero)]
    simp only [Finsupp.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single q]
    · rw [hqp.factorization]
      have e1 : (2 ^ a).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hqp.dvd_of_dvd_pow h))
      have e2 : c.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hc'
      rw [e1, e2]; simp
    · intro r hr hrq
      rw [(hS r hr).1.factorization]
      simp [Finsupp.single_apply, hrq]
    · intro h; exact absurd hq h
  set x' := ordCompl[2] x with hx'
  have hx'0 : x' ≠ 0 := (Nat.ordCompl_pos 2 hx.ne').ne'
  have hxx' : x' ∣ x := Nat.ordCompl_dvd x 2
  have hxy' : x' ∣ 2 ^ a * c * ∏ q ∈ S, q := by
    rw [← hxy]; exact Dvd.dvd.mul_right hxx' y
  have hcop2 : x'.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hx.ne').symm
  have hcop3 : x'.Coprime (2 ^ a * c) := Nat.Coprime.mul_right (hcop2.pow_right a) hcop
  have hxP : x' ∣ ∏ q ∈ S, q := hcop3.dvd_of_dvd_mul_left hxy'
  have memS : ∀ q : ℕ, q.Prime → q ∣ x' → q ∈ S := by
    intro q hq hqx
    have : q ∣ ∏ r ∈ S, r := hqx.trans hxP
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp this
    have := (Nat.prime_dvd_prime_iff_eq hq (hS r hr).1).mp hqr
    rwa [this]
  have sq : ∀ q ∈ S, ∀ z : ℕ, z ∣ y → q * q ∣ x' * z → False := by
    intro q hq z hz h
    have h1 : q * q ∣ 2 ^ a * c * ∏ q ∈ S, q := by
      rw [← hxy]; exact h.trans (mul_dvd_mul hxx' hz)
    have h2 : q ^ 2 ∣ 2 ^ a * c * ∏ q ∈ S, q := by rwa [pow_two]
    have := (((hS q hq).1).pow_dvd_iff_le_factorization hN0).mp h2
    rw [key q hq] at this
    omega
  have hsf : Squarefree x' := by
    intro q hq
    have hq1 : IsUnit q := by
      by_contra hnu
      obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 from fun h => hnu (h ▸ isUnit_one))
      have hpx : p * p ∣ x' := (mul_dvd_mul hpq hpq).trans hq
      exact sq p (memS p hp ((Dvd.intro _ rfl).trans hpx)) 1 (one_dvd _) (by simpa using hpx)
    exact hq1
  have hpf : x'.primeFactors = S.filter (fun q => ¬ q ∣ y) := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨hq, hqx, -⟩
      refine ⟨memS q hq hqx, fun hqy => ?_⟩
      exact sq q (memS q hq hqx) y dvd_rfl ((mul_dvd_mul hqx hqy))
    · rintro ⟨hqS, hqy⟩
      have hq := (hS q hqS).1
      have hq2 : ¬ q ∣ 2 * c := (hS q hqS).2
      have h2 : ¬ q ∣ 2 := fun h => hq2 (h.mul_right c)
      have hqN : q ∣ x * y := by
        rw [hxy]
        exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun r => r) hqS) _
      have hqx : q ∣ x := ((Nat.Prime.dvd_mul hq).mp hqN).resolve_right hqy
      have hxeq : x = 2 ^ (x.factorization 2) * x' := (Nat.ordProj_mul_ordCompl_eq_self x 2).symm
      have hq2' : q.Coprime (2 ^ (x.factorization 2)) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_two).mpr (fun h => h2 (h ▸ dvd_rfl)))
      rw [hxeq] at hqx
      exact ⟨hq, hq2'.dvd_of_dvd_mul_left hqx, hx'0⟩
  rw [← hpf]
  exact (Nat.prod_primeFactors_of_squarefree hsf).symm
