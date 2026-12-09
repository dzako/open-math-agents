import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1_H1_R1
import Mathlib

namespace Erdos1052UnitaryFormula

open Finset

private lemma primeFactors_prod_pow {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq_prime, hq_dvd, _⟩
    obtain ⟨p, hpS, hp_dvd⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hp_dvd)
    exact hq_eq ▸ hpS
  · intro hqS
    have hq_mem : q ∈ n.primeFactors := hS hqS
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_pos : 0 < n.factorization q :=
      hq_prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq_mem)
    refine ⟨hq_prime, ?_, ?_⟩
    · exact dvd_trans (dvd_pow_self q (Nat.ne_of_gt hq_pos))
        (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hqS)
    · rw [Finset.prod_ne_zero_iff]
      intro p hpS
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hpS)).ne_zero

private lemma sum_unitary_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_nbij (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    let f : ℕ → ℕ := fun p => p ^ n.factorization p
    have hprod_n : (∏ p ∈ S, f p) * (∏ p ∈ n.primeFactors \ S, f p) = n := by
      rw [mul_comm, Finset.prod_sdiff hS]
      exact Nat.prod_factorization_pow_eq_self hn_ne
    have hfS_pos : 0 < ∏ p ∈ S, f p := by
      apply Finset.prod_pos
      intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
    have hdvd : (∏ p ∈ S, f p) ∣ n := ⟨∏ p ∈ n.primeFactors \ S, f p, hprod_n.symm⟩
    have hdiv : n / (∏ p ∈ S, f p) = ∏ p ∈ n.primeFactors \ S, f p :=
      Nat.div_eq_of_eq_mul_left hfS_pos (by rw [mul_comm]; exact hprod_n.symm)
    have hcop : (∏ p ∈ S, f p).Coprime (n / (∏ p ∈ S, f p)) := by
      rw [hdiv]
      apply Nat.Coprime.prod_left
      intro p hpS
      apply Nat.Coprime.prod_right
      intro q hqS'
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqS').1
      have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hqS').2 (h ▸ hpS)
      exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
    rw [Finset.mem_insert]
    by_cases heq : ∏ p ∈ S, f p = n
    · exact Or.inl heq
    · right
      rw [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
      have hle : ∏ p ∈ S, f p ≤ n := Nat.le_of_dvd hn hdvd
      exact ⟨⟨hfS_pos, lt_of_le_of_ne hle heq⟩, hdvd, hcop⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    have h1 := primeFactors_prod_pow hn_ne hS₁
    have h2 := primeFactors_prod_pow hn_ne hS₂
    rw [← h1, ← h2, heq]
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_insert] at hd
    have hdm : d ∣ n ∧ d.Coprime (n / d) ∧ 0 < d := by
      rcases hd with hd_eq | hd'
      · rw [hd_eq]
        exact ⟨dvd_refl n, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n, hn⟩
      · rw [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd'
        exact ⟨hd'.2.1, hd'.2.2, hd'.1.1⟩
    rcases hdm with ⟨hdvd, hcop, hd_pos⟩
    have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
    have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn_ne
    refine ⟨d.primeFactors, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hnot_div : ¬ p ∣ n / d := by
        intro hdiv
        have hg : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd hdiv
        rw [hcop.gcd_eq_one] at hg
        exact hp_prime.not_dvd_one hg
      have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
      have hnd_ne : n / d ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hn_eq
        exact hn_ne hn_eq
      conv_lhs => rw [hn_eq]
      rw [Nat.factorization_mul hd_ne hnd_ne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot_div, add_zero]
    calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
          Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])
      _ = d := Nat.factorization_prod_pow_eq_self hd_ne

private theorem solve_H1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1_H1_R1.H1 := by
  intro n
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨hsum, hn⟩
    refine ⟨hn, ?_⟩
    have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
      simp [Erdos1052.properUnitaryDivisors]
    have h := sum_unitary_eq_prod hn
    rw [Finset.sum_insert hnot, hsum] at h
    omega
  · rintro ⟨hn, hprod⟩
    have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
      simp [Erdos1052.properUnitaryDivisors]
    have h := sum_unitary_eq_prod hn
    rw [Finset.sum_insert hnot] at h
    exact ⟨by omega, hn⟩

end Erdos1052UnitaryFormula

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1_H1_R1.H1 :=
  Erdos1052UnitaryFormula.solve_H1
