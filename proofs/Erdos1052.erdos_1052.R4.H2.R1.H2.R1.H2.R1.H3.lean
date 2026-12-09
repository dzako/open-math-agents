import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1

/-!
# Proof of Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H2.R1.H3

Each `q ∈ T` contributes a factor of the odd prime `p` to `1 + q ^ v_q(n)`, so
`p ^ |T| ∣ ∏_{q ∈ n.primeFactors} (1 + q ^ v_q(n)) = 2 * n`; by coprimality
with `2`, `p ^ |T| ∣ n`, hence `|T| ≤ n.factorization p`.
-/

open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1.H3 := by
  intro n p hn hp hp2 T hT hdiv
  have hdvd_prod : p ^ T.card ∣ ∏ q ∈ T, (1 + q ^ n.factorization q) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hdiv
  have hprod_dvd : (∏ q ∈ T, (1 + q ^ n.factorization q)) ∣ 2 * n := by
    rw [← balance_eq hn]
    exact Finset.prod_dvd_prod_of_subset T n.primeFactors (fun q => 1 + q ^ n.factorization q) hT
  have hdvd_2n : p ^ T.card ∣ 2 * n := hdvd_prod.trans hprod_dvd
  have hcop : Nat.Coprime (p ^ T.card) 2 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left T.card
  have hdvd_n : p ^ T.card ∣ n := hcop.dvd_of_dvd_mul_left hdvd_2n
  exact (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hdvd_n
