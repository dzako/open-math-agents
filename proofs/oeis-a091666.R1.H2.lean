import OMAReductions.R_oeis_a091666_R1
import Mathlib

namespace OMA.P_oeis_a091666_R1_H2

open Filter

private lemma two_mul_sq_le_two_pow {n : ℕ} (hn : 7 ≤ n) : 2 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h7 ih =>
    have h2 : 2 * (n + 1) ^ 2 ≤ 2 * (2 * n ^ 2) := by nlinarith
    calc 2 * (n + 1) ^ 2 ≤ 2 * (2 * n ^ 2) := h2
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

private lemma primeAt_le_two_mul_sq {n : ℕ} (hn : 7 ≤ n) :
    OMA.S_oeis_a091666.primeAt n ≤ 2 * n ^ 2 := by
  by_contra hgt
  push Not at hgt
  set m := n ^ 2 with hm_def
  have hm4 : 4 ≤ m := by rw [hm_def]; nlinarith
  have hm0 : 0 < 2 * m := by omega
  have hcb_ne : m.centralBinom ≠ 0 := m.centralBinom_ne_zero
  have h1 : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m hm4
  have hpow : ∀ p ∈ m.centralBinom.primeFactors,
      p ^ m.centralBinom.factorization p ≤ 2 * m := fun p _ => by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le hm0
  have hcb_le : m.centralBinom ≤ (2 * m) ^ m.centralBinom.primeFactors.card := by
    calc m.centralBinom
        = ∏ p ∈ m.centralBinom.primeFactors, p ^ m.centralBinom.factorization p :=
          Nat.prod_primeFactors_pow_factorization hcb_ne
      _ ≤ ∏ _p ∈ m.centralBinom.primeFactors, (2 * m) :=
          Finset.prod_le_prod' hpow
      _ = (2 * m) ^ m.centralBinom.primeFactors.card := by
          rw [Finset.prod_const]
  have hsub : m.centralBinom.primeFactors ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ m.centralBinom.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp))
    have hple : p ≤ 2 * m := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m.centralBinom.factorization p := Nat.pow_le_pow_right hprime.pos hpos
        _ ≤ 2 * m := hpow p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  have hcard_le : m.centralBinom.primeFactors.card ≤ n := by
    have hle := Finset.card_le_card hsub
    have hcnt : ((Finset.range (2 * m + 1)).filter Nat.Prime).card =
        Nat.count Nat.Prime (2 * m + 1) := by
      rw [Nat.count_eq_card_filter_range]
    have hlt_nth : 2 * m + 1 ≤ Nat.nth Nat.Prime (n - 1) := by
      change 2 * n ^ 2 + 1 ≤ OMA.S_oeis_a091666.primeAt n
      omega
    have hcnt_le : Nat.count Nat.Prime (2 * m + 1) ≤ n - 1 := by
      calc Nat.count Nat.Prime (2 * m + 1)
          ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) := Nat.count_monotone _ hlt_nth
        _ = n - 1 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
    omega
  have hbound : m * m.centralBinom ≤ 4 ^ m := by
    have h2n : 2 * m ≤ 2 ^ n := two_mul_sq_le_two_pow hn
    have hml : m ≤ 2 ^ n := by omega
    calc m * m.centralBinom
        ≤ m * (2 * m) ^ m.centralBinom.primeFactors.card := Nat.mul_le_mul_left m hcb_le
      _ ≤ m * (2 * m) ^ n := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) hcard_le)
      _ ≤ 2 ^ n * (2 ^ n) ^ n := Nat.mul_le_mul hml (Nat.pow_le_pow_left h2n n)
      _ = 2 ^ (n + n * n) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by rw [hm_def]; nlinarith)
      _ = 4 ^ m := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  omega

end OMA.P_oeis_a091666_R1_H2

theorem OMA.solution : OMA.R_oeis_a091666_R1.H2 := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (7 : ℕ)] with n hn
  have hle : OMA.S_oeis_a091666.primeAt n ≤ n ^ 3 := by
    have h := OMA.P_oeis_a091666_R1_H2.primeAt_le_two_mul_sq hn
    nlinarith
  have hpos : (0 : ℝ) < (OMA.S_oeis_a091666.primeAt n : ℝ) := by
    have h2 : 2 ≤ Nat.nth Nat.Prime (n - 1) := by
      have := Nat.add_two_le_nth_prime (n - 1); omega
    exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime (n - 1))
  calc Real.log (OMA.S_oeis_a091666.primeAt n : ℝ)
      ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log hpos (by exact_mod_cast hle)
    _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
