import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1
import Mathlib

namespace RobinCAEngine

open Real Finset Filter
open scoped ArithmeticFunction.sigma

/- ## 1. Prime-Power Formula and Colossally Abundant Maximizer at `ε = 1/28` (`m = 55440`) -/

lemma sigma_prime_pow_val (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) = ∑ i ∈ range (a + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := a)

lemma sigma_prime_pow_mul (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) * (p - 1) = p ^ (a + 1) - 1 := by
  rw [sigma_prime_pow_val p hp a]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : 1 ≤ p := hp.one_le
  have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
  rw [h1] at h
  omega

lemma sigma_prime_pow_lt (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) * (p - 1) < p ^ (a + 1) := by
  have h := sigma_prime_pow_mul p hp a
  have hpos : 0 < p ^ (a + 1) := pow_pos hp.pos _
  omega

lemma sigma_prime_pow_div_lt (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) : ℝ) / (p ^ a : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlt : ((σ 1 (p ^ a) * (p - 1) : ℕ) : ℝ) < ((p ^ (a + 1) : ℕ) : ℝ) := by
    exact_mod_cast sigma_prime_pow_lt p hp a
  rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_pow, pow_succ] at hlt
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith

def aStar (p : ℕ) : ℕ :=
  if p = 2 then 4
  else if p = 3 then 2
  else if p = 5 ∨ p = 7 ∨ p = 11 then 1
  else 0

lemma sigma_pow_exact (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) = (p ^ (a + 1) - 1) / (p - 1) := by
  have h := sigma_prime_pow_mul p hp a
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← h, Nat.mul_div_cancel _ hp1]

lemma ca28_prime_factor_lt (p : ℕ) (hp : p.Prime) (a : ℕ) (hne : a ≠ aStar p) :
    (σ 1 (p ^ a) * p ^ aStar p) ^ 28 * p ^ aStar p <
      (σ 1 (p ^ aStar p) * p ^ a) ^ 28 * p ^ a := by
  by_cases h2 : p = 2
  · subst h2
    simp only [aStar, ↓reduceIte] at hne ⊢
    by_cases ha : a < 6
    · rw [sigma_pow_exact 2 (by decide) a, sigma_pow_exact 2 (by decide) 4]
      interval_cases a <;> (try contradiction) <;> decide
    · have ha6 : 6 ≤ a := by omega
      have hsig : σ 1 (2 ^ a) < 2 ^ (a + 1) := by
        simpa using sigma_prime_pow_lt 2 (by decide) a
      have hpow : (σ 1 (2 ^ a) * 2 ^ 4) ^ 28 * 2 ^ 4 < (2 ^ (a + 1) * 2 ^ 4) ^ 28 * 2 ^ 4 := by
        have h1 : σ 1 (2 ^ a) * 2 ^ 4 < 2 ^ (a + 1) * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
        exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h1 (by decide)) (by positivity)
      have h16 : σ 1 (2 ^ 4) = 31 := by rw [sigma_pow_exact 2 (by decide) 4]; decide
      rw [h16]
      have htail : (2 * 2 ^ 4) ^ 28 * 2 ^ 4 ≤ 31 ^ 28 * 2 ^ 6 := by decide
      have h2a : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha6
      calc (σ 1 (2 ^ a) * 2 ^ 4) ^ 28 * 2 ^ 4
          < (2 ^ (a + 1) * 2 ^ 4) ^ 28 * 2 ^ 4 := hpow
        _ = (2 * 2 ^ 4) ^ 28 * 2 ^ 4 * (2 ^ a) ^ 28 := by rw [pow_succ]; ring
        _ ≤ 31 ^ 28 * 2 ^ 6 * (2 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
        _ ≤ 31 ^ 28 * 2 ^ a * (2 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2a)
        _ = (31 * 2 ^ a) ^ 28 * 2 ^ a := by ring
  · by_cases h3 : p = 3
    · subst h3
      simp only [aStar, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hne ⊢
      by_cases ha : a < 3
      · rw [sigma_pow_exact 3 (by decide) a, sigma_pow_exact 3 (by decide) 2]
        interval_cases a <;> (try contradiction) <;> decide
      · have ha3 : 3 ≤ a := by omega
        have hsig : σ 1 (3 ^ a) * 2 < 3 ^ (a + 1) := sigma_prime_pow_lt 3 (by decide) a
        have h9 : σ 1 (3 ^ 2) = 13 := by rw [sigma_pow_exact 3 (by decide) 2]; decide
        rw [h9]
        have htail : (3 * 3 ^ 2) ^ 28 * 3 ^ 2 ≤ (2 * 13) ^ 28 * 3 ^ 3 := by decide
        have h3a : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha3
        have hmul : 2 ^ 28 * ((σ 1 (3 ^ a) * 3 ^ 2) ^ 28 * 3 ^ 2) <
            2 ^ 28 * ((13 * 3 ^ a) ^ 28 * 3 ^ a) := by
          have h1 : (σ 1 (3 ^ a) * 2 * 3 ^ 2) ^ 28 * 3 ^ 2 < (3 ^ (a + 1) * 3 ^ 2) ^ 28 * 3 ^ 2 := by
            have h0 : σ 1 (3 ^ a) * 2 * 3 ^ 2 < 3 ^ (a + 1) * 3 ^ 2 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
            exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
          calc 2 ^ 28 * ((σ 1 (3 ^ a) * 3 ^ 2) ^ 28 * 3 ^ 2)
              = (σ 1 (3 ^ a) * 2 * 3 ^ 2) ^ 28 * 3 ^ 2 := by ring
            _ < (3 ^ (a + 1) * 3 ^ 2) ^ 28 * 3 ^ 2 := h1
            _ = (3 * 3 ^ 2) ^ 28 * 3 ^ 2 * (3 ^ a) ^ 28 := by rw [pow_succ]; ring
            _ ≤ (2 * 13) ^ 28 * 3 ^ 3 * (3 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
            _ ≤ (2 * 13) ^ 28 * 3 ^ a * (3 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3a)
            _ = 2 ^ 28 * ((13 * 3 ^ a) ^ 28 * 3 ^ a) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases h5 : p = 5
      · subst h5
        simp only [aStar, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, true_or, ↓reduceIte] at hne ⊢
        by_cases ha : a = 0
        · subst ha; rw [sigma_pow_exact 5 (by decide) 0, sigma_pow_exact 5 (by decide) 1]; decide
        · have ha2 : 2 ≤ a := by omega
          have hsig : σ 1 (5 ^ a) * 4 < 5 ^ (a + 1) := sigma_prime_pow_lt 5 (by decide) a
          have h51 : σ 1 (5 ^ 1) = 6 := by rw [sigma_pow_exact 5 (by decide) 1]; decide
          rw [h51]
          have htail : (5 * 5 ^ 1) ^ 28 * 5 ^ 1 ≤ (4 * 6) ^ 28 * 5 ^ 2 := by decide
          have h5a : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
          have hmul : 4 ^ 28 * ((σ 1 (5 ^ a) * 5 ^ 1) ^ 28 * 5 ^ 1) <
              4 ^ 28 * ((6 * 5 ^ a) ^ 28 * 5 ^ a) := by
            have h1 : (σ 1 (5 ^ a) * 4 * 5 ^ 1) ^ 28 * 5 ^ 1 < (5 ^ (a + 1) * 5 ^ 1) ^ 28 * 5 ^ 1 := by
              have h0 : σ 1 (5 ^ a) * 4 * 5 ^ 1 < 5 ^ (a + 1) * 5 ^ 1 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
              exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
            calc 4 ^ 28 * ((σ 1 (5 ^ a) * 5 ^ 1) ^ 28 * 5 ^ 1)
                = (σ 1 (5 ^ a) * 4 * 5 ^ 1) ^ 28 * 5 ^ 1 := by ring
              _ < (5 ^ (a + 1) * 5 ^ 1) ^ 28 * 5 ^ 1 := h1
              _ = (5 * 5 ^ 1) ^ 28 * 5 ^ 1 * (5 ^ a) ^ 28 := by rw [pow_succ]; ring
              _ ≤ (4 * 6) ^ 28 * 5 ^ 2 * (5 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
              _ ≤ (4 * 6) ^ 28 * 5 ^ a * (5 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5a)
              _ = 4 ^ 28 * ((6 * 5 ^ a) ^ 28 * 5 ^ a) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
      · by_cases h7 : p = 7
        · subst h7
          simp only [aStar, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
            show (7 : ℕ) ≠ 5 by decide, true_or, false_or, ↓reduceIte] at hne ⊢
          by_cases ha : a = 0
          · subst ha; rw [sigma_pow_exact 7 (by decide) 0, sigma_pow_exact 7 (by decide) 1]; decide
          · have ha2 : 2 ≤ a := by omega
            have hsig : σ 1 (7 ^ a) * 6 < 7 ^ (a + 1) := sigma_prime_pow_lt 7 (by decide) a
            have h71 : σ 1 (7 ^ 1) = 8 := by rw [sigma_pow_exact 7 (by decide) 1]; decide
            rw [h71]
            have htail : (7 * 7 ^ 1) ^ 28 * 7 ^ 1 ≤ (6 * 8) ^ 28 * 7 ^ 2 := by decide
            have h7a : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha2
            have hmul : 6 ^ 28 * ((σ 1 (7 ^ a) * 7 ^ 1) ^ 28 * 7 ^ 1) <
                6 ^ 28 * ((8 * 7 ^ a) ^ 28 * 7 ^ a) := by
              have h1 : (σ 1 (7 ^ a) * 6 * 7 ^ 1) ^ 28 * 7 ^ 1 < (7 ^ (a + 1) * 7 ^ 1) ^ 28 * 7 ^ 1 := by
                have h0 : σ 1 (7 ^ a) * 6 * 7 ^ 1 < 7 ^ (a + 1) * 7 ^ 1 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
                exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
              calc 6 ^ 28 * ((σ 1 (7 ^ a) * 7 ^ 1) ^ 28 * 7 ^ 1)
                  = (σ 1 (7 ^ a) * 6 * 7 ^ 1) ^ 28 * 7 ^ 1 := by ring
                _ < (7 ^ (a + 1) * 7 ^ 1) ^ 28 * 7 ^ 1 := h1
                _ = (7 * 7 ^ 1) ^ 28 * 7 ^ 1 * (7 ^ a) ^ 28 := by rw [pow_succ]; ring
                _ ≤ (6 * 8) ^ 28 * 7 ^ 2 * (7 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
                _ ≤ (6 * 8) ^ 28 * 7 ^ a * (7 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h7a)
                _ = 6 ^ 28 * ((8 * 7 ^ a) ^ 28 * 7 ^ a) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
        · by_cases h11 : p = 11
          · subst h11
            simp only [aStar, show (11 : ℕ) ≠ 2 by decide, show (11 : ℕ) ≠ 3 by decide,
              show (11 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 7 by decide, or_true, ↓reduceIte] at hne ⊢
            by_cases ha : a = 0
            · subst ha; rw [sigma_pow_exact 11 (by decide) 0, sigma_pow_exact 11 (by decide) 1]; decide
            · have ha2 : 2 ≤ a := by omega
              have hsig : σ 1 (11 ^ a) * 10 < 11 ^ (a + 1) := sigma_prime_pow_lt 11 (by decide) a
              have h111 : σ 1 (11 ^ 1) = 12 := by rw [sigma_pow_exact 11 (by decide) 1]; decide
              rw [h111]
              have htail : (11 * 11 ^ 1) ^ 28 * 11 ^ 1 ≤ (10 * 12) ^ 28 * 11 ^ 2 := by decide
              have h11a : 11 ^ 2 ≤ 11 ^ a := Nat.pow_le_pow_right (by decide) ha2
              have hmul : 10 ^ 28 * ((σ 1 (11 ^ a) * 11 ^ 1) ^ 28 * 11 ^ 1) <
                  10 ^ 28 * ((12 * 11 ^ a) ^ 28 * 11 ^ a) := by
                have h1 : (σ 1 (11 ^ a) * 10 * 11 ^ 1) ^ 28 * 11 ^ 1 < (11 ^ (a + 1) * 11 ^ 1) ^ 28 * 11 ^ 1 := by
                  have h0 : σ 1 (11 ^ a) * 10 * 11 ^ 1 < 11 ^ (a + 1) * 11 ^ 1 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
                  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
                calc 10 ^ 28 * ((σ 1 (11 ^ a) * 11 ^ 1) ^ 28 * 11 ^ 1)
                    = (σ 1 (11 ^ a) * 10 * 11 ^ 1) ^ 28 * 11 ^ 1 := by ring
                  _ < (11 ^ (a + 1) * 11 ^ 1) ^ 28 * 11 ^ 1 := h1
                  _ = (11 * 11 ^ 1) ^ 28 * 11 ^ 1 * (11 ^ a) ^ 28 := by rw [pow_succ]; ring
                  _ ≤ (10 * 12) ^ 28 * 11 ^ 2 * (11 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
                  _ ≤ (10 * 12) ^ 28 * 11 ^ a * (11 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h11a)
                  _ = 10 ^ 28 * ((12 * 11 ^ a) ^ 28 * 11 ^ a) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
          · have hp13 : 13 ≤ p := by
              have hp2 := hp.two_le
              by_contra hlt
              push Not at hlt
              interval_cases p <;> (try contradiction) <;> exact absurd hp (by decide)
            have haStar0 : aStar p = 0 := by simp [aStar, h2, h3, h5, h7, h11]
            rw [haStar0] at hne ⊢
            have ha1 : 1 ≤ a := by omega
            have hsig1 : σ 1 1 = 1 := by simp
            simp only [pow_zero, mul_one, hsig1, one_mul]
            have hsig : σ 1 (p ^ a) * (p - 1) < p ^ (a + 1) := sigma_prime_pow_lt p hp a
            have hratio : p ^ 28 ≤ (p - 1) ^ 28 * p := by
              have hle : p * 12 ≤ (p - 1) * 13 := by omega
              have h13 : 13 ^ 28 ≤ 12 ^ 28 * 13 := by decide
              have hmul1 : 12 ^ 28 * p ^ 28 ≤ 12 ^ 28 * ((p - 1) ^ 28 * p) := by
                calc 12 ^ 28 * p ^ 28
                    = (p * 12) ^ 28 := by ring
                  _ ≤ ((p - 1) * 13) ^ 28 := Nat.pow_le_pow_left hle 28
                  _ = (p - 1) ^ 28 * 13 ^ 28 := by ring
                  _ ≤ (p - 1) ^ 28 * (12 ^ 28 * 13) := Nat.mul_le_mul_left _ h13
                  _ ≤ (p - 1) ^ 28 * (12 ^ 28 * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp13)
                  _ = 12 ^ 28 * ((p - 1) ^ 28 * p) := by ring
              exact Nat.le_of_mul_le_mul_left hmul1 (by positivity)
            have hpa : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp.pos ha1
            have hmul : (p - 1) ^ 28 * (σ 1 (p ^ a)) ^ 28 < (p - 1) ^ 28 * ((p ^ a) ^ 28 * p ^ a) := by
              calc (p - 1) ^ 28 * (σ 1 (p ^ a)) ^ 28
                  = (σ 1 (p ^ a) * (p - 1)) ^ 28 := by ring
                _ < (p ^ (a + 1)) ^ 28 := Nat.pow_lt_pow_left hsig (by decide)
                _ = p ^ 28 * (p ^ a) ^ 28 := by rw [pow_succ]; ring
                _ ≤ (p - 1) ^ 28 * p * (p ^ a) ^ 28 := Nat.mul_le_mul_right _ hratio
                _ ≤ (p - 1) ^ 28 * p ^ a * (p ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpa)
                _ = (p - 1) ^ 28 * ((p ^ a) ^ 28 * p ^ a) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul

lemma ca28_prime_factor_le (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) * p ^ aStar p) ^ 28 * p ^ aStar p ≤
      (σ 1 (p ^ aStar p) * p ^ a) ^ 28 * p ^ a := by
  by_cases h : a = aStar p
  · subst h; exact le_rfl
  · exact (ca28_prime_factor_lt p hp a h).le

lemma sigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn]
  apply Finset.prod_congr rfl
  intro p hp
  rw [sigma_prime_pow_val p (Nat.prime_of_mem_primeFactors hp)]

lemma prod_primeFactors_extend {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hsub : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ n.factorization p = n := by
  rw [← Finset.prod_subset hsub]
  · exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro p _ hp
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ n.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hp hmem
    simp [h0]

lemma sigma_eq_prod_extend {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hsub : n.primeFactors ⊆ S) :
    σ 1 n = ∏ p ∈ S, σ 1 (p ^ n.factorization p) := by
  rw [← Finset.prod_subset hsub]
  · exact sigma_eq_prod_primeFactors hn
  · intro p _ hp
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ n.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hp hmem
    simp [h0]

lemma fac_55440 (p : ℕ) : (55440 : ℕ).factorization p = aStar p := by
  have h55440 : (55440 : ℕ) = 2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 := by norm_num
  rw [h55440]
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h2.factorization, h3.factorization, h5.factorization, h7.factorization,
    h11.factorization, Finsupp.single_apply, aStar]
  split_ifs <;> omega

lemma primeFactors_55440 : (55440 : ℕ).primeFactors = {2, 3, 5, 7, 11} := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac_55440]
  simp only [aStar, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

theorem ca28_global (n : ℕ) (hn : n ≠ 0) :
    (σ 1 n * 55440) ^ 28 * 55440 ≤ (σ 1 55440 * n) ^ 28 * n := by
  let S := n.primeFactors ∪ {2, 3, 5, 7, 11}
  have hn_sub : n.primeFactors ⊆ S := Finset.subset_union_left
  have hm_sub : (55440 : ℕ).primeFactors ⊆ S := by rw [primeFactors_55440]; exact Finset.subset_union_right
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_of_mem_primeFactors hp
    · decide
    · decide
    · decide
    · decide
    · decide
  have hprod : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) ≤
      ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) :=
    Finset.prod_le_prod' fun p hp => ca28_prime_factor_le p (hS_prime p hp) (n.factorization p)
  have hLHS : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) =
      (σ 1 n * 55440) ^ 28 * 55440 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
    have h1 := sigma_eq_prod_extend hn hn_sub
    have h2 : ∏ p ∈ S, p ^ aStar p = 55440 := by
      simpa [fac_55440] using prod_primeFactors_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub
    rw [← h1, h2]
  have hRHS : ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) =
      (σ 1 55440 * n) ^ 28 * n := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    have h1 : ∏ p ∈ S, σ 1 (p ^ aStar p) = σ 1 55440 := by
      simpa [fac_55440] using (sigma_eq_prod_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub).symm
    have h2 := prod_primeFactors_extend hn hn_sub
    rw [h1, h2]
  rwa [hLHS, hRHS] at hprod

theorem ca28_strict (n : ℕ) (hn : n ≠ 0) (hne : n ≠ 55440) :
    (σ 1 n * 55440) ^ 28 * 55440 < (σ 1 55440 * n) ^ 28 * n := by
  let S := n.primeFactors ∪ {2, 3, 5, 7, 11}
  have hn_sub : n.primeFactors ⊆ S := Finset.subset_union_left
  have hm_sub : (55440 : ℕ).primeFactors ⊆ S := by rw [primeFactors_55440]; exact Finset.subset_union_right
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_of_mem_primeFactors hp
    · decide
    · decide
    · decide
    · decide
    · decide
  have hex : ∃ p ∈ S, n.factorization p ≠ aStar p := by
    by_contra hall
    push_neg at hall
    have heq : n = 55440 := by
      rw [← prod_primeFactors_extend hn hn_sub, ← prod_primeFactors_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub]
      apply Finset.prod_congr rfl
      intro p hp
      rw [hall p hp, fac_55440]
    exact hne heq
  obtain ⟨p0, hp0, hne0⟩ := hex
  have hprod : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) <
      ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) := by
    rw [← Finset.mul_prod_erase _ _ hp0, ← Finset.mul_prod_erase _ _ hp0]
    apply Nat.mul_lt_mul_of_lt_of_le
    · exact ca28_prime_factor_lt p0 (hS_prime p0 hp0) (n.factorization p0) hne0
    · exact Finset.prod_le_prod' fun p hp => ca28_prime_factor_le p (hS_prime p (Finset.mem_of_mem_erase hp)) (n.factorization p)
    · apply Finset.prod_pos
      intro p hp
      have hp' := hS_prime p (Finset.mem_of_mem_erase hp)
      have hsig_pos : 0 < σ 1 (p ^ aStar p) := by
        rw [sigma_prime_pow_val p hp']
        exact Finset.sum_pos (fun _ _ => pow_pos hp'.pos _) ⟨0, by simp⟩
      exact Nat.mul_pos (pow_pos (Nat.mul_pos hsig_pos (pow_pos hp'.pos _)) _) (pow_pos hp'.pos _)
  have hLHS : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) =
      (σ 1 n * 55440) ^ 28 * 55440 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    have h1 := sigma_eq_prod_extend hn hn_sub
    have h2 : ∏ p ∈ S, p ^ aStar p = 55440 := by
      simpa [fac_55440] using prod_primeFactors_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub
    rw [← h1, h2]
  have hRHS : ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) =
      (σ 1 55440 * n) ^ 28 * n := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    have h1 : ∏ p ∈ S, σ 1 (p ^ aStar p) = σ 1 55440 := by
      simpa [fac_55440] using (sigma_eq_prod_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub).symm
    have h2 := prod_primeFactors_extend hn hn_sub
    rw [h1, h2]
  rwa [hLHS, hRHS] at hprod

lemma sigma_55440 : σ 1 55440 = 232128 := by
  have h := sigma_eq_prod_extend (S := {2, 3, 5, 7, 11}) (by decide : (55440 : ℕ) ≠ 0)
    (by rw [primeFactors_55440])
  rw [h]
  simp only [fac_55440, aStar, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11} : Finset ℕ)),
    Finset.prod_singleton]
  simp only [show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 7 by decide,
    show (2 : ℕ) ≠ 11 by decide, show (3 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 2 by decide,
    show (5 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
    show (7 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 2 by decide, show (11 : ℕ) ≠ 3 by decide,
    show (11 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 7 by decide, ↓reduceIte, true_or, false_or, or_true]
  rw [sigma_pow_exact 2 (by decide), sigma_pow_exact 3 (by decide),
    sigma_pow_exact 5 (by decide), sigma_pow_exact 7 (by decide),
    sigma_pow_exact 11 (by decide)]
  decide

/- ## 2. Tight Lower Bound `17808 / 10000 < exp eulerMascheroniConstant` -/

lemma log_step_lt_trap (m : ℕ) (hm : 0 < m) :
    log ((m + 1 : ℝ) / (m : ℝ)) < 1 / (2 * (m : ℝ)) + 1 / (2 * ((m : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let u : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by
    dsimp only [u]; rw [div_lt_one (by linarith)]; linarith
  have hratio : ((m : ℝ) + 1) / (m : ℝ) = (1 + u) / (1 - u) := by
    dsimp only [u]; field_simp; ring
  rw [hratio, log_div (by linarith) (by linarith)]
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rw [abs_of_pos hu0]; exact hu1)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -u) (by rw [abs_neg, abs_of_pos hu0]; exact hu1)
  have hsum_log : HasSum (fun k : ℕ => (u ^ (k + 1) - (-u) ^ (k + 1)) / ((k : ℝ) + 1)) (log (1 + u) - log (1 - u)) := by
    have hfn : (fun k : ℕ => (u ^ (k + 1) - (-u) ^ (k + 1)) / ((k : ℝ) + 1)) =
        (fun k : ℕ => u ^ (k + 1) / ((k : ℝ) + 1) - (-u) ^ (k + 1) / ((k : ℝ) + 1)) := by
      ext k; ring
    have hval : log (1 + u) - log (1 - u) = -log (1 - u) - -log (1 - -u) := by
      rw [sub_neg_eq_add]; ring
    rw [hfn, hval]
    exact h1.sub h2
  have hgeom1 : HasSum (fun k : ℕ => u ^ (k + 1)) (u / (1 - u)) := by
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using (hasSum_geometric_of_lt_one hu0.le hu1).mul_left u
  have hgeom2 : HasSum (fun k : ℕ => (-u) ^ (k + 1)) ((-u) / (1 + u)) := by
    have hnorm : ‖(-u)‖ < 1 := by rw [Real.norm_eq_abs, abs_neg, abs_of_pos hu0]; exact hu1
    have hfn : (fun k : ℕ => (-u) ^ (k + 1)) = (fun k : ℕ => (-u) * (-u) ^ k) := by
      ext k; ring
    have hval : (-u) / (1 + u) = (-u) * (1 - -u)⁻¹ := by
      rw [sub_neg_eq_add, div_eq_mul_inv]
    rw [hfn, hval]
    exact (hasSum_geometric_of_norm_lt_one hnorm).mul_left (-u)
  have hsum_dom : HasSum (fun k : ℕ => u ^ (k + 1) - (-u) ^ (k + 1)) (1 / (2 * (m : ℝ)) + 1 / (2 * ((m : ℝ) + 1))) := by
    have hval : 1 / (2 * (m : ℝ)) + 1 / (2 * ((m : ℝ) + 1)) = u / (1 - u) - (-u) / (1 + u) := by
      have hden : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
      have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
      have h1u : 1 - u ≠ 0 := by linarith
      have h2u : 1 + u ≠ 0 := by linarith
      dsimp only [u] at h1u h2u ⊢
      field_simp
      ring
    rw [hval]
    exact hgeom1.sub hgeom2
  have hle : ∀ k : ℕ, (u ^ (k + 1) - (-u) ^ (k + 1)) / ((k : ℝ) + 1) ≤ u ^ (k + 1) - (-u) ^ (k + 1) := by
    intro k
    have hnn : 0 ≤ u ^ (k + 1) - (-u) ^ (k + 1) := by
      rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, Even.neg_pow ⟨r, rfl⟩]; linarith
      · rw [hr, Odd.neg_pow ⟨r, rfl⟩]; rw [sub_neg_eq_add]; positivity
    exact div_le_self hnn (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlt2 : (u ^ 3 - (-u) ^ 3) / ((2 : ℝ) + 1) < u ^ 3 - (-u) ^ 3 := by
    have hpos : 0 < u ^ 3 - (-u) ^ 3 := by
      have : u ^ 3 - (-u) ^ 3 = 2 * u ^ 3 := by ring
      rw [this]; positivity
    linarith
  exact hasSum_lt hle (i := 2) (by simpa using hlt2) hsum_log hsum_dom

lemma trap_seq_lt_gamma (n : ℕ) :
    (harmonic n : ℝ) - log ((n : ℝ) + 1) + 1 / (2 * ((n : ℝ) + 1)) < eulerMascheroniConstant := by
  let a : ℕ → ℝ := fun k => (harmonic k : ℝ) - log ((k : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 1))
  have hstrict : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    dsimp only [a]
    have hH : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
      simp [harmonic_succ]
    rw [hH]
    have hlog := log_step_lt_trap (k + 1) (Nat.succ_pos k)
    have hdiv : log ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) =
        log (((k + 1 : ℕ) : ℝ) + 1) - log ((k + 1 : ℕ) : ℝ) :=
      log_div (by positivity) (by positivity)
    rw [hdiv] at hlog
    push_cast at hlog ⊢
    have hhalf : (1 : ℝ) / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith
  have htend : Tendsto a atTop (nhds eulerMascheroniConstant) := by
    have h1 : Tendsto eulerMascheroniSeq atTop (nhds eulerMascheroniConstant) :=
      tendsto_eulerMascheroniSeq
    have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * ((k : ℝ) + 1))) atTop (nhds 0) := by
      have : Tendsto (fun k : ℕ => (2 * ((k : ℝ) + 1))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop |>.const_mul_atTop (by norm_num))
      simpa [one_div] using this
    simpa [a, eulerMascheroniSeq] using h1.add h2
  have hle : a (n + 1) ≤ eulerMascheroniConstant :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨n + 1, fun m hm => hstrict.monotone hm⟩)
  exact (hstrict (Nat.lt_succ_self n)).trans_le hle

lemma exp_gamma_gt : (17808 : ℝ) / 10000 < exp eulerMascheroniConstant := by
  have hγ := trap_seq_lt_gamma 25
  have hH : harmonic 25 = 34052522467 / 8923714800 := by norm_num [harmonic_succ, harmonic_zero]
  have hHr : ((harmonic 25 : ℚ) : ℝ) = 34052522467 / 8923714800 := by rw [hH]; push_cast; norm_num
  rw [hHr] at hγ
  have hsum : ∑ k ∈ range 15, ((34224132367 / 8923714800 : ℝ) ^ k / (k.factorial : ℝ)) ≤
      exp (34224132367 / 8923714800 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 15
  have hnum : (26 : ℝ) * (17808 / 10000) <
      ∑ k ∈ range 15, ((34224132367 / 8923714800 : ℝ) ^ k / (k.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (26 : ℝ) * (17808 / 10000) < exp (34224132367 / 8923714800 : ℝ) := hnum.trans_le hsum
  have hγ' : (34224132367 / 8923714800 : ℝ) - log 26 < eulerMascheroniConstant := by
    have : ((25 : ℕ) : ℝ) + 1 = 26 := by norm_num
    rw [this] at hγ
    linarith
  have he := exp_lt_exp.mpr hγ'
  rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 26)] at he
  linarith

/- ## 3. Rational Exponential Upper Bound & 10-Interval Cover of `[10080, 131072]` -/

lemma exp_lt_of_rat (m : ℕ) (d y : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h : (2718281829 / 1000000000 : ℝ) ^ m *
      (∑ k ∈ range 8, d ^ k / (k.factorial : ℝ) + d ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8)) < y) :
    exp ((m : ℝ) + d) < y := by
  have he1 : exp (1 : ℝ) ≤ 2718281829 / 1000000000 := by
    linarith [exp_one_lt_d9]
  have hm : exp (m : ℝ) ≤ (2718281829 / 1000000000 : ℝ) ^ m := by
    rw [show exp (m : ℝ) = exp 1 ^ m by simp]
    exact pow_le_pow_left₀ (exp_pos _).le he1 m
  have hd_bnd : exp d ≤ ∑ k ∈ range 8, d ^ k / (k.factorial : ℝ) +
      d ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) := by
    have hb := Real.exp_bound' hd0 hd1 (n := 8) (by decide)
    norm_num at hb ⊢
    exact hb
  rw [exp_add]
  exact (mul_le_mul hm hd_bnd (exp_pos _).le (by positivity)).trans_lt h

lemma robin_of_interval (lo hi : ℕ) (r u : ℝ) (hlo : 1 < lo) (hr0 : 0 < r) (hu0 : 1 < u)
    (h1 : (232128 / 55440 : ℝ) ^ 28 * ((hi : ℝ) / 55440) < r ^ 28)
    (h2 : exp (r / (17808 / 10000 : ℝ)) < u)
    (h3 : exp u < (lo : ℝ)) :
    ∀ n : ℕ, lo ≤ n → n ≤ hi → (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  intro n hnlo hnhi
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hca_nat := ca28_global n hn0
  rw [sigma_55440] at hca_nat
  have hca_real : ((σ 1 n : ℝ) * 55440) ^ 28 * 55440 ≤ ((232128 : ℝ) * n) ^ 28 * n := by
    exact_mod_cast hca_nat
  have hsig_r : (σ 1 n : ℝ) / n < r := by
    have hpow_lt : ((σ 1 n : ℝ) / n) ^ 28 < r ^ 28 := by
      have hdiv : ((σ 1 n : ℝ) / n) ^ 28 ≤ (232128 / 55440 : ℝ) ^ 28 * ((n : ℝ) / 55440) := by
        rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
        have h1' : (σ 1 n : ℝ) ^ 28 * (55440 ^ 28 * 55440) ≤ (232128 : ℝ) ^ 28 * (n : ℝ) ^ 28 * n := by
          linarith [show ((σ 1 n : ℝ) * 55440) ^ 28 * 55440 = (σ 1 n : ℝ) ^ 28 * (55440 ^ 28 * 55440) by ring,
            show ((232128 : ℝ) * n) ^ 28 * n = (232128 : ℝ) ^ 28 * (n : ℝ) ^ 28 * n by ring]
        have h2' : (232128 : ℝ) ^ 28 / 55440 ^ 28 * ((n : ℝ) / 55440) * (n : ℝ) ^ 28 =
            ((232128 : ℝ) ^ 28 * (n : ℝ) ^ 28 * n) / (55440 ^ 28 * 55440) := by ring
        rw [h2', le_div_iff₀ (by positivity)]
        exact h1'
      have hnhi' : (n : ℝ) ≤ hi := by exact_mod_cast hnhi
      have hmono : (232128 / 55440 : ℝ) ^ 28 * ((n : ℝ) / 55440) ≤
          (232128 / 55440 : ℝ) ^ 28 * ((hi : ℝ) / 55440) := by
        gcongr
      exact hdiv.trans_lt (hmono.trans_lt h1)
    by_contra hge
    push_neg at hge
    exact (not_le_of_gt hpow_lt) (pow_le_pow_left₀ hr0.le hge 28)
  have hlog_n : u < log (n : ℝ) := by
    rw [lt_log_iff_exp_lt hnpos]
    have hlo' : (lo : ℝ) ≤ n := by exact_mod_cast hnlo
    exact h3.trans_le hlo'
  have hll_n : r / (17808 / 10000 : ℝ) < log (log (n : ℝ)) := by
    rw [lt_log_iff_exp_lt (by linarith)]
    exact h2.trans hlog_n
  have hll_pos : 0 < log (log (n : ℝ)) := by
    have : 0 < r / (17808 / 10000 : ℝ) := by positivity
    linarith
  have hprod : r < exp eulerMascheroniConstant * log (log (n : ℝ)) := by
    have h1' : r < (17808 / 10000 : ℝ) * log (log (n : ℝ)) := by
      rwa [div_lt_iff₀ (by norm_num : (0 : ℝ) < 17808 / 10000), mul_comm] at hll_n
    have h2' : (17808 / 10000 : ℝ) * log (log (n : ℝ)) < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
      mul_lt_mul_of_pos_right exp_gamma_gt hll_pos
    exact h1'.trans h2'
  have hfin : (σ 1 n : ℝ) / n < exp eulerMascheroniConstant * log (log (n : ℝ)) := hsig_r.trans hprod
  rw [div_lt_iff₀ hnpos] at hfin
  linarith

lemma robin_ge_10080 (n : ℕ) (hlo : 10080 ≤ n) (hhi : n ≤ 131072) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  by_cases h1 : n ≤ 11000
  · exact robin_of_interval 10080 11000 (39538 / 10000) (92139 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (39538 / 10000 / (17808 / 10000) - 2) (92139 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 9 (2139 / 10000) (10080 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n hlo h1
  by_cases h2 : n ≤ 12500
  · exact robin_of_interval 11000 12500 (39712 / 10000) (93028 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (39712 / 10000 / (17808 / 10000) - 2) (93028 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 9 (3028 / 10000) (11000 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h2
  by_cases h3 : n ≤ 14800
  · exact robin_of_interval 12500 14800 (39953 / 10000) (94301 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (39953 / 10000 / (17808 / 10000) - 2) (94301 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 9 (4301 / 10000) (12500 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h3
  by_cases h4 : n ≤ 18500
  · exact robin_of_interval 14800 18500 (40271 / 10000) (95994 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (40271 / 10000 / (17808 / 10000) - 2) (95994 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 9 (5994 / 10000) (14800 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h4
  by_cases h5 : n ≤ 24500
  · exact robin_of_interval 18500 24500 (40679 / 10000) (98222 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (40679 / 10000 / (17808 / 10000) - 2) (98222 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 9 (8222 / 10000) (18500 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h5
  by_cases h6 : n ≤ 34500
  · exact robin_of_interval 24500 34500 (41180 / 10000) (101028 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (41180 / 10000 / (17808 / 10000) - 2) (101028 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 10 (1028 / 10000) (24500 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h6
  by_cases h7 : n ≤ 51000
  · exact robin_of_interval 34500 51000 (41766 / 10000) (104428 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (41766 / 10000 / (17808 / 10000) - 2) (104428 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 10 (4428 / 10000) (34500 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h7
  by_cases h8 : n ≤ 79000
  · exact robin_of_interval 51000 79000 (42422 / 10000) (108341 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (42422 / 10000 / (17808 / 10000) - 2) (108341 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 10 (8341 / 10000) (51000 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h8
  by_cases h9 : n ≤ 125000
  · exact robin_of_interval 79000 125000 (43124 / 10000) (112706 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (43124 / 10000 / (17808 / 10000) - 2) (112706 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 11 (2706 / 10000) (79000 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) h9
  · exact robin_of_interval 125000 131072 (43516 / 10000) (116254 / 10000) (by decide) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert exp_lt_of_rat 2 (43516 / 10000 / (17808 / 10000) - 2) (116254 / 10000)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring)
      (by convert exp_lt_of_rat 11 (6254 / 10000) (125000 : ℝ)
            (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2 <;> norm_num)
      n (by omega) hhi

/- ## 4. Covering `(5040, 10080)` via 7-Smooth Decomposition + Prime-Product Bounds -/

lemma robin_threshold_5041 (n : ℕ) (hn : 5040 < n) :
    (381 : ℝ) / 100 < exp eulerMascheroniConstant * log (log (n : ℝ)) := by
  have h1 : exp ((381 / 100 : ℝ) / (17808 / 10000)) < 851 / 100 := by
    convert exp_lt_of_rat 2 (381 / 100 / (17808 / 10000) - 2) (851 / 100)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; ring
  have h2 : exp (851 / 100 : ℝ) < (5041 : ℝ) := by
    convert exp_lt_of_rat 8 (51 / 100) (5041 : ℝ)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) using 2; norm_num
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : (851 : ℝ) / 100 < log (n : ℝ) := by
    rw [lt_log_iff_exp_lt hnpos]
    have : (5041 : ℝ) ≤ n := by exact_mod_cast (by omega : 5041 ≤ n)
    exact h2.trans_le this
  have hll : (381 / 100 : ℝ) / (17808 / 10000) < log (log (n : ℝ)) := by
    rw [lt_log_iff_exp_lt (by linarith)]
    exact h1.trans hlog
  have hll_pos : 0 < log (log (n : ℝ)) := by linarith [show (0 : ℝ) < (381 / 100) / (17808 / 10000) by norm_num]
  have hprod1 : (381 : ℝ) / 100 < (17808 / 10000 : ℝ) * log (log (n : ℝ)) := by
    rwa [div_lt_iff₀ (by norm_num : (0 : ℝ) < 17808 / 10000), mul_comm] at hll
  exact hprod1.trans (mul_lt_mul_of_pos_right exp_gamma_gt hll_pos)

lemma sigma_div_le_prod_primeFactors (n : ℕ) (hn : n ≠ 0) :
    (σ 1 n : ℝ) / n ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hsig := sigma_eq_prod_primeFactors hn
  have hprod := Nat.prod_primeFactors_pow_factorization hn
  have hsig_r : (σ 1 n : ℝ) = ∏ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p) : ℝ) := by
    exact_mod_cast hsig
  have hprod_r : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
    exact_mod_cast hprod
  rw [hsig_r, hprod_r, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod
  · intro p _; positivity
  · intro p hp
    have hpow := sigma_prime_pow_div_lt p (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
    simpa [Nat.cast_pow] using hpow.le

lemma prod_p_div_pred_bound (s : Finset ℕ) (hpr : ∀ p ∈ s, p.Prime)
    (b : ℕ) (hb : ∀ p ∈ s, b ≤ p) (hb2 : 2 ≤ b) :
    ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ((b : ℝ) / ((b : ℝ) - 1)) ^ s.card := by
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (hpr p hp).one_lt
    positivity
  · intro p hp
    have hbp : (b : ℝ) ≤ p := by exact_mod_cast hb p hp
    have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

lemma sigma_lt_of_ge_primes (m : ℕ) (hm : m ≠ 0) (b : ℕ) (hb2 : 2 ≤ b)
    (hmin : ∀ p ∈ m.primeFactors, b ≤ p) :
    (σ 1 m : ℝ) / m ≤ ((b : ℝ) / ((b : ℝ) - 1)) ^ m.primeFactors.card :=
  (sigma_div_le_prod_primeFactors m hm).trans
    (prod_p_div_pred_bound m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) b hmin hb2)

lemma pow_card_le_of_min_prime (m : ℕ) (hm : m ≠ 0) (b : ℕ)
    (hmin : ∀ p ∈ m.primeFactors, b ≤ p) :
    b ^ m.primeFactors.card ≤ m := by
  have h1 : b ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, b := by simp
  rw [h1]
  have h2 : ∏ p ∈ m.primeFactors, b ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    apply Finset.prod_le_prod'
    intro p hp
    have hpos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    exact (hmin p hp).trans (by simpa using Nat.pow_le_pow_right hp_pos hpos)
  exact h2.trans_eq (Nat.prod_primeFactors_pow_factorization hm).symm

lemma prod_le_prod_of_subset_ge_one {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℝ)
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hone : ∀ u : Finset ℕ, (∀ x ∈ u, 1 ≤ f x) → 1 ≤ ∏ x ∈ u, f x := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert a u ha ih =>
      intro hu
      rw [Finset.prod_insert ha]
      have ha1 : 1 ≤ f a := hu a (Finset.mem_insert_self a u)
      have hu1 : 1 ≤ ∏ x ∈ u, f x := ih (fun x hx => hu x (Finset.mem_insert_of_mem hx))
      nlinarith
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := hone (t \ s) (fun x hx => hf x (Finset.sdiff_subset hx))
  have h2 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => by linarith [hf x (hst hx)])
  nlinarith

lemma card_le_of_prod_lt (m : ℕ) (hm : m ≠ 0) (b k : ℕ) (hmin : ∀ p ∈ m.primeFactors, b ≤ p)
    (hlt : m < b ^ (k + 1)) : m.primeFactors.card ≤ k := by
  by_contra h
  have hge : k + 1 ≤ m.primeFactors.card := by omega
  have hb1 : 1 ≤ b := by
    by_cases h0 : b = 0
    · subst h0; simp at hlt
    · omega
  have := (Nat.pow_le_pow_right hb1 hge).trans (pow_card_le_of_min_prime m hm b hmin)
  omega

/-- Smooth part `2^a * 3^b * 5^c * 7^d` check for `5040 < n < 10080` with `30 ∣ n ∨ 42 ∣ n`. -/
def check7Smooth : Bool :=
  (List.range 14).all fun a =>
    (List.range 9).all fun b =>
      (List.range 6).all fun c =>
        (List.range 5).all fun d =>
          let r := 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d
          let sr := (2 ^ (a + 1) - 1) * ((3 ^ (b + 1) - 1) / 2) * ((5 ^ (c + 1) - 1) / 4) * ((7 ^ (d + 1) - 1) / 6)
          if (30 ∣ r || 42 ∣ r) && r < 10080 then
            (if 5040 < r then sr * 100 < 381 * r else true) &&
            (if r * 11 < 10080 then sr * 1100 < 3810 * r else true) &&
            (if r * 143 < 10080 then sr * 14300 < 45720 * r else true)
          else true

lemma check7Smooth_true : check7Smooth = true := by decide

lemma sigma_lt_381_of_30_or_42 (n : ℕ) (hlo : 5040 < n) (hhi : n < 10080)
    (h3042 : 30 ∣ n ∨ 42 ∣ n) : (σ 1 n : ℝ) / n < 381 / 100 := by
  have hn0 : n ≠ 0 := by omega
  · -- Write `n = r * m` where `r = 2^a * 3^b * 5^c * 7^d` and `gcd(m, 210) = 1`
    let a := n.factorization 2
    let b := n.factorization 3
    let c := n.factorization 5
    let d := n.factorization 7
    let r := 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d
    have hr_dvd : r ∣ n := by
      have h1 : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
      have h2 : 3 ^ b ∣ n := Nat.ordProj_dvd n 3
      have h3 : 5 ^ c ∣ n := Nat.ordProj_dvd n 5
      have h4 : 7 ^ d ∣ n := Nat.ordProj_dvd n 7
      have hc12 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow _ _
      have hc123 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
        ((by decide : Nat.Coprime 2 5).pow _ _).mul_left ((by decide : Nat.Coprime 3 5).pow _ _)
      have hc1234 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
        (((by decide : Nat.Coprime 2 7).pow _ _).mul_left ((by decide : Nat.Coprime 3 7).pow _ _)).mul_left
          ((by decide : Nat.Coprime 5 7).pow _ _)
      exact hc1234.mul_dvd_of_dvd_of_dvd (hc123.mul_dvd_of_dvd_of_dvd (hc12.mul_dvd_of_dvd_of_dvd h1 h2) h3) h4
    let m := n / r
    have hrm : r * m = n := Nat.mul_div_cancel' hr_dvd
    have hr_pos : 0 < r := by positivity
    have hm_pos : 0 < m := by
      by_contra hm0
      have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
      rw [h0, mul_zero] at hrm; exact hn0 hrm.symm
    have hm_ne0 : m ≠ 0 := hm_pos.ne'
    have hnot : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), ¬ p ∣ m := by
      intro p hp hdvd
      have hpr : p.Prime := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide
      have hfac : p ^ (n.factorization p + 1) ∣ n := by
        have hpr_dvd : p ^ n.factorization p ∣ r := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
          · exact dvd_mul_of_dvd_right dvd_rfl _
        nth_rw 2 [← hrm]
        rw [pow_succ]
        exact mul_dvd_mul hpr_dvd hdvd
      have hle := (hpr.pow_dvd_iff_le_factorization hn0).mp hfac
      omega
    have hcop_rm : Nat.Coprime r m := by
      refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_
      · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (hnot 2 (by simp))).pow_left _
      · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (hnot 3 (by simp))).pow_left _
      · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (hnot 5 (by simp))).pow_left _
      · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (hnot 7 (by simp))).pow_left _
    have hm_ge11 : ∀ p ∈ m.primeFactors, 11 ≤ p := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := fun h => hnot 2 (by simp) (h ▸ hdvd)
      have hne3 : p ≠ 3 := fun h => hnot 3 (by simp) (h ▸ hdvd)
      have hne5 : p ≠ 5 := fun h => hnot 5 (by simp) (h ▸ hdvd)
      have hne7 : p ≠ 7 := fun h => hnot 7 (by simp) (h ▸ hdvd)
      by_contra hlt; push Not at hlt
      interval_cases p <;> (try contradiction) <;> exact absurd hpr (by decide)
    have hr_lt : r < 10080 := by
      have : r ≤ r * m := Nat.le_mul_of_pos_right r hm_pos
      omega
    have ha_lt : a < 14 := by
      by_contra h; have : 2 ^ 14 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ a ≤ r := Nat.le_mul_of_pos_right _ (by positivity) |>.trans
        (Nat.le_mul_of_pos_right _ (by positivity)) |>.trans (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    have hb_lt : b < 9 := by
      by_contra h; have : 3 ^ 9 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      have : 3 ^ b ≤ r := by
        calc 3 ^ b ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
          _ ≤ 2 ^ a * 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ r := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hc_lt : c < 6 := by
      by_contra h; have : 5 ^ 6 ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
      have : 5 ^ c ≤ r := by
        calc 5 ^ c ≤ 2 ^ a * 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_left _ (by positivity)
          _ ≤ r := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hd_lt : d < 5 := by
      by_contra h; have : 7 ^ 5 ≤ 7 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have : 7 ^ d ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hr_3042 : 30 ∣ r ∨ 42 ∣ r := by
      have hcop30 : Nat.Coprime 30 m := by
        have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
        rw [h30]
        refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
            have := hm_ge11 2 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm_ne0⟩); omega)
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
            have := hm_ge11 3 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm_ne0⟩); omega)
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
            have := hm_ge11 5 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm_ne0⟩); omega)
      have hcop42 : Nat.Coprime 42 m := by
        have h42 : (42 : ℕ) = 2 * 3 * 7 := by norm_num
        rw [h42]
        refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
            have := hm_ge11 2 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm_ne0⟩); omega)
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
            have := hm_ge11 3 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm_ne0⟩); omega)
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
            have := hm_ge11 7 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm_ne0⟩); omega)
      rcases h3042 with h30 | h42
      · left; rw [← hrm] at h30; exact hcop30.dvd_of_dvd_mul_right h30
      · right; rw [← hrm] at h42; exact hcop42.dvd_of_dvd_mul_right h42
    have hchk := check7Smooth_true
    simp only [check7Smooth, List.all_eq_true, List.mem_range] at hchk
    have hinst := hchk a ha_lt b hb_lt c hc_lt d hd_lt
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hinst
    have hcond_p : (30 ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∨ 42 ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) ∧
        2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d < 10080 := ⟨hr_3042, hr_lt⟩
    rw [if_pos hcond_p] at hinst
    simp only [Bool.and_eq_true] at hinst
    have hsr : σ 1 r = (2 ^ (a + 1) - 1) * ((3 ^ (b + 1) - 1) / 2) *
        ((5 ^ (c + 1) - 1) / 4) * ((7 ^ (d + 1) - 1) / 6) := by
      have hc12 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow _ _
      have hc123 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
        ((by decide : Nat.Coprime 2 5).pow _ _).mul_left ((by decide : Nat.Coprime 3 5).pow _ _)
      have hc1234 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
        (((by decide : Nat.Coprime 2 7).pow _ _).mul_left ((by decide : Nat.Coprime 3 7).pow _ _)).mul_left
          ((by decide : Nat.Coprime 5 7).pow _ _)
      dsimp only [r]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1234,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc123,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc12,
        sigma_pow_exact 2 (by decide), sigma_pow_exact 3 (by decide),
        sigma_pow_exact 5 (by decide), sigma_pow_exact 7 (by decide)]
      simp
    have hsig_n : (σ 1 n : ℝ) / n = ((σ 1 r : ℝ) / r) * ((σ 1 m : ℝ) / m) := by
      rw [← hrm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_rm]
      push_cast; ring
    rw [hsig_n]
    by_cases hm1 : m = 1
    · have hr_gt : 5040 < r := by rw [hm1, mul_one] at hrm; omega
      have h1 := hinst.1.1
      rw [if_pos (show 5040 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d from hr_gt)] at h1
      simp only [decide_eq_true_eq] at h1
      rw [← hsr] at h1
      have h1r : (σ 1 r : ℝ) * 100 < 381 * r := by exact_mod_cast h1
      have hr_pos_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
      have hm_sig : (σ 1 m : ℝ) / m = 1 := by rw [hm1]; norm_num [ArithmeticFunction.sigma_one_apply]
      rw [hm_sig, mul_one, div_lt_iff₀ hr_pos_r]; linarith
    · have hm_ge_11 : 11 ≤ m := by
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hm1
        have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hm_ne0⟩
        exact (hm_ge11 p hp_mem).trans (Nat.le_of_dvd hm_pos hp.2)
      have hr11 : r * 11 < 10080 := by
        have hle : r * 11 ≤ r * m := Nat.mul_le_mul_left r hm_ge_11
        omega
      by_cases hm143 : m < 143
      · have hcard : m.primeFactors.card ≤ 1 := by
          by_contra hge
          have h2 : 1 < m.primeFactors.card := by omega
          rw [Finset.one_lt_card] at h2
          rcases h2 with ⟨p1, hp1, p2, hp2, hne⟩
          have hpr1 := Nat.prime_of_mem_primeFactors hp1
          have hpr2 := Nat.prime_of_mem_primeFactors hp2
          have h11_1 := hm_ge11 p1 hp1
          have h11_2 := hm_ge11 p2 hp2
          have hprod143 : 143 ≤ p1 * p2 := by
            by_cases h1 : p1 = 11
            · have hp2_13 : 13 ≤ p2 := by
                by_contra hlt; push Not at hlt
                interval_cases p2 <;> (try omega) <;> exact absurd hpr2 (by decide)
              nlinarith
            · have hp1_13 : 13 ≤ p1 := by
                by_contra hlt; push Not at hlt
                interval_cases p1 <;> (try omega) <;> exact absurd hpr1 (by decide)
              nlinarith
          have hsub : ({p1, p2} : Finset ℕ) ⊆ m.primeFactors := by
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> assumption
          have hprod_le : p1 * p2 ≤ m := by
            calc p1 * p2 = ∏ p ∈ ({p1, p2} : Finset ℕ), p := (Finset.prod_pair (f := id) hne).symm
              _ ≤ ∏ p ∈ m.primeFactors, p :=
                Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
              _ ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
                apply Finset.prod_le_prod'
                intro p hp
                have hpos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (by
                  rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
                exact Nat.le_self_pow (by omega) p
              _ = m := (Nat.prod_primeFactors_pow_factorization hm_ne0).symm
          omega
        have hm_bnd : (σ 1 m : ℝ) / m ≤ 11 / 10 := by
          have h := sigma_lt_of_ge_primes m hm_ne0 11 (by decide) hm_ge11
          calc (σ 1 m : ℝ) / m ≤ ((11 : ℝ) / ((11 : ℝ) - 1)) ^ m.primeFactors.card := h
            _ ≤ ((11 : ℝ) / ((11 : ℝ) - 1)) ^ 1 := pow_le_pow_right₀ (by norm_num) hcard
            _ = 11 / 10 := by norm_num
        have h2 := hinst.1.2
        rw [if_pos (show 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 < 10080 from hr11)] at h2
        simp only [decide_eq_true_eq] at h2
        rw [← hsr] at h2
        have h2r : (σ 1 r : ℝ) * 1100 < 3810 * r := by exact_mod_cast h2
        have hr_pos_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
        calc (σ 1 r : ℝ) / r * ((σ 1 m : ℝ) / m)
            ≤ (σ 1 r : ℝ) / r * (11 / 10) := mul_le_mul_of_nonneg_left hm_bnd (by positivity)
          _ < 381 / 100 := by
            have heq : (σ 1 r : ℝ) / r * (11 / 10) = (σ 1 r : ℝ) * 11 / (10 * r) := by ring
            rw [heq, div_lt_iff₀ (by positivity)]; linarith
      · have hr143 : r * 143 < 10080 := by
          have hle : r * 143 ≤ r * m := Nat.mul_le_mul_left r (by omega)
          omega
        have hcard : m.primeFactors.card ≤ 2 := by
          have hm_lt : m < 11 ^ 3 := by
            have hr30 : 30 ≤ r := by
              rcases hr_3042 with h | h
              · exact Nat.le_of_dvd hr_pos h
              · have := Nat.le_of_dvd hr_pos h; omega
            have hmul : 30 * m ≤ r * m := Nat.mul_le_mul_right m hr30
            have h11 : 11 ^ 3 = 1331 := by norm_num
            omega
          exact card_le_of_prod_lt m hm_ne0 11 2 hm_ge11 hm_lt
        have hm_bnd : (σ 1 m : ℝ) / m ≤ 143 / 120 := by
          have h := sigma_div_le_prod_primeFactors m hm_ne0
          by_cases hc1 : m.primeFactors.card ≤ 1
          · calc (σ 1 m : ℝ) / m ≤ ((11 : ℝ) / ((11 : ℝ) - 1)) ^ m.primeFactors.card :=
                sigma_lt_of_ge_primes m hm_ne0 11 (by decide) hm_ge11
              _ ≤ ((11 : ℝ) / ((11 : ℝ) - 1)) ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
              _ ≤ 143 / 120 := by norm_num
          · have hc2 : m.primeFactors.card = 2 := by omega
            rw [Finset.card_eq_two] at hc2
            rcases hc2 with ⟨p1, p2, hne, hset⟩
            have hp1_pr : p1.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
            have hp2_pr : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
            have hp1_11 : 11 ≤ p1 := hm_ge11 p1 (by rw [hset]; simp)
            have hp2_11 : 11 ≤ p2 := hm_ge11 p2 (by rw [hset]; simp)
            have hbound : ((p1 : ℝ) / ((p1 : ℝ) - 1)) * ((p2 : ℝ) / ((p2 : ℝ) - 1)) ≤ 143 / 120 := by
              have hmono : ∀ a b : ℕ, 2 ≤ a → a ≤ b → (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
                intro a b ha hab
                have ha' : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
                have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
                rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
              by_cases h1 : p1 = 11
              · have hp2_13 : 13 ≤ p2 := by
                  by_contra hlt; push Not at hlt
                  interval_cases p2 <;> (try omega) <;> exact absurd hp2_pr (by decide)
                have hb1 : (p1 : ℝ) / ((p1 : ℝ) - 1) = 11 / 10 := by subst h1; norm_num
                have hb2 := hmono 13 p2 (by decide) hp2_13
                rw [hb1]; norm_num at hb2 ⊢; linarith
              · have hp1_13 : 13 ≤ p1 := by
                  by_contra hlt; push Not at hlt
                  interval_cases p1 <;> (try omega) <;> exact absurd hp1_pr (by decide)
                have hb1 := hmono 13 p1 (by decide) hp1_13
                have hb2 := hmono 11 p2 (by decide) hp2_11
                have := mul_le_mul hb1 hb2 (by
                  have : (1 : ℝ) < p2 := by exact_mod_cast hp2_pr.one_lt
                  positivity) (by norm_num)
                norm_num at this ⊢; linarith
            rw [hset, Finset.prod_pair hne] at h
            exact h.trans hbound
        have h3 := hinst.2
        rw [if_pos (show 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 143 < 10080 from hr143)] at h3
        simp only [decide_eq_true_eq] at h3
        rw [← hsr] at h3
        have h3r : (σ 1 r : ℝ) * 14300 < 45720 * r := by exact_mod_cast h3
        have hr_pos_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
        calc (σ 1 r : ℝ) / r * ((σ 1 m : ℝ) / m)
            ≤ (σ 1 r : ℝ) / r * (143 / 120) := mul_le_mul_of_nonneg_left hm_bnd (by positivity)
          _ < 381 / 100 := by
            have heq : (σ 1 r : ℝ) / r * (143 / 120) = (σ 1 r : ℝ) * 143 / (120 * r) := by ring
            rw [heq, div_lt_iff₀ (by positivity)]; linarith

lemma sigma_lt_381_of_not_30_42 (n : ℕ) (hhi : n < 10080) (hn0 : n ≠ 0)
    (h3042 : ¬ (30 ∣ n ∨ 42 ∣ n)) : (σ 1 n : ℝ) / n < 381 / 100 := by
  · -- `¬ (30 ∣ n) ∧ ¬ (42 ∣ n)` → one of `2 ∤ n`, `3 ∤ n`, or `(5 ∤ n ∧ 7 ∤ n)`!
    push Not at h3042
    have hcase : ¬ 2 ∣ n ∨ ¬ 3 ∣ n ∨ (¬ 5 ∣ n ∧ ¬ 7 ∣ n) := by
      by_contra h; push Not at h
      rcases h with ⟨h2, h3, h57⟩
      have h6 : 6 ∣ n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
      by_cases h5 : 5 ∣ n
      · exact h3042.1 ((by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5)
      · exact h3042.2 ((by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h6 (h57 h5))
    -- Helper: product of `p/(p-1)` over `n.primeFactors` when skipping a prime
    have hprod_ge : ∀ (S : Finset ℕ) (b : ℕ), (∀ p ∈ S, p.Prime) → (∀ p ∈ S, b ≤ p) →
        b ^ S.card ≤ ∏ p ∈ S, p := by
      intro S b _ hb
      simpa using Finset.prod_le_prod' (fun p hp => hb p hp)
    have hrad_le : ∏ p ∈ n.primeFactors, p ≤ n := by
      calc ∏ p ∈ n.primeFactors, p
          ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
            apply Finset.prod_le_prod'
            intro p hp
            have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (by
              rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
            exact Nat.le_self_pow (by omega) p
        _ = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
    rcases hcase with h2 | h3 | ⟨h5, h7⟩
    · -- `2 ∤ n`: split off `{3, 5, 7}` (remaining primes ≥ 11)
      let S := n.primeFactors \ {3, 5, 7}
      have hS_ge11 : ∀ p ∈ S, 11 ≤ p := by
        intro p hp
        simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp
        have hpr := Nat.prime_of_mem_primeFactors hp.1
        have hne2 : p ≠ 2 := by intro h; subst h; exact h2 (Nat.dvd_of_mem_primeFactors hp.1)
        by_contra hlt; push Not at hlt
        interval_cases p <;> (try simp_all) <;> exact absurd hpr (by decide)
      have hScard : S.card ≤ 3 := by
        by_contra h; have h4 : 4 ≤ S.card := by omega
        have h1 : 11 ^ 4 ≤ ∏ p ∈ S, p := (Nat.pow_le_pow_right (by decide) h4).trans
          (hprod_ge S 11 (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) hS_ge11)
        have h2' : ∏ p ∈ S, p ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
        omega
      have hsplit : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
          ((3 / 2 : ℝ) * (5 / 4) * (7 / 6)) * ((11 / 10 : ℝ) ^ 3) := by
        have hsub : n.primeFactors ⊆ {3, 5, 7} ∪ S := by
          intro p hp; simp only [S, Finset.mem_union, Finset.mem_sdiff]; tauto
        have h1 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
            ∏ p ∈ ({3, 5, 7} ∪ S), ((p : ℝ) / ((p : ℝ) - 1)) :=
          prod_le_prod_of_subset_ge_one hsub _ fun p hp => by
            have hp_gt : (1 : ℝ) < p := by
              simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff] at hp
              rcases hp with (rfl | rfl | rfl) | hp
              · norm_num
              · norm_num
              · norm_num
              · exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).one_lt
            rw [one_le_div (by linarith)]; linarith
        have hdisj : Disjoint ({3, 5, 7} : Finset ℕ) S := Finset.disjoint_sdiff
        rw [Finset.prod_union hdisj] at h1
        have h357 : ∏ p ∈ ({3, 5, 7} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = (3 / 2 : ℝ) * (5 / 4) * (7 / 6) := by
          norm_num
        have hSb : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (11 / 10 : ℝ) ^ 3 := by
          have := prod_p_div_pred_bound S (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
            11 hS_ge11 (by decide)
          have h11 : ((11 : ℝ) / ((11 : ℝ) - 1)) ^ S.card ≤ (11 / 10 : ℝ) ^ 3 := by
            rw [show (11 : ℝ) / ((11 : ℝ) - 1) = 11 / 10 by norm_num]
            exact pow_le_pow_right₀ (by norm_num) hScard
          exact this.trans h11
        rw [h357] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hSb (by norm_num))
      exact ((sigma_div_le_prod_primeFactors n hn0).trans hsplit).trans_lt (by norm_num)
    · -- `3 ∤ n`: split off `{2, 5, 7}` (remaining primes ≥ 11, at most 3 of them since `11^4 > 10080`)
      let S := n.primeFactors \ {2, 5, 7}
      have hS_ge11 : ∀ p ∈ S, 11 ≤ p := by
        intro p hp
        simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp
        have hpr := Nat.prime_of_mem_primeFactors hp.1
        have hne3 : p ≠ 3 := by intro h; subst h; exact h3 (Nat.dvd_of_mem_primeFactors hp.1)
        by_contra hlt; push Not at hlt
        interval_cases p <;> (try simp_all) <;> exact absurd hpr (by decide)
      have hScard : S.card ≤ 3 := by
        by_contra h; have h4 : 4 ≤ S.card := by omega
        have h1 : 11 ^ 4 ≤ ∏ p ∈ S, p := (Nat.pow_le_pow_right (by decide) h4).trans
          (hprod_ge S 11 (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) hS_ge11)
        have h2' : ∏ p ∈ S, p ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
        omega
      by_cases hS3 : S.card ≤ 2
      · have hsplit : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
            ((2 / 1 : ℝ) * (5 / 4) * (7 / 6)) * ((11 / 10 : ℝ) ^ 2) := by
          have hsub : n.primeFactors ⊆ {2, 5, 7} ∪ S := by
            intro p hp; simp only [S, Finset.mem_union, Finset.mem_sdiff]; tauto
          have h1 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
              ∏ p ∈ ({2, 5, 7} ∪ S), ((p : ℝ) / ((p : ℝ) - 1)) :=
            prod_le_prod_of_subset_ge_one hsub _ fun p hp => by
              have hp_gt : (1 : ℝ) < p := by
                simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff] at hp
                rcases hp with (rfl | rfl | rfl) | hp
                · norm_num
                · norm_num
                · norm_num
                · exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).one_lt
              rw [one_le_div (by linarith)]; linarith
          rw [Finset.prod_union Finset.disjoint_sdiff] at h1
          have h257 : ∏ p ∈ ({2, 5, 7} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = (2 / 1 : ℝ) * (5 / 4) * (7 / 6) := by
            norm_num
          have hSb : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (11 / 10 : ℝ) ^ 2 := by
            have := prod_p_div_pred_bound S (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
              11 hS_ge11 (by decide)
            have h11 : ((11 : ℝ) / ((11 : ℝ) - 1)) ^ S.card ≤ (11 / 10 : ℝ) ^ 2 := by
              rw [show (11 : ℝ) / ((11 : ℝ) - 1) = 11 / 10 by norm_num]
              exact pow_le_pow_right₀ (by norm_num) hS3
            exact this.trans h11
          rw [h257] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hSb (by norm_num))
        exact ((sigma_div_le_prod_primeFactors n hn0).trans hsplit).trans_lt (by norm_num)
      · have hS1331 : 1331 ≤ ∏ p ∈ S, p := by
          have h3' : 3 ≤ S.card := by omega
          exact (Nat.pow_le_pow_right (by decide : 1 ≤ 11) h3').trans
            (hprod_ge S 11 (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) hS_ge11)
        have hnot57 : ¬ (5 ∈ n.primeFactors ∧ 7 ∈ n.primeFactors) := by
          rintro ⟨h5m, h7m⟩
          have hsub : insert 5 (insert 7 S) ⊆ n.primeFactors := by
            intro p hp
            simp only [S, Finset.mem_insert, Finset.mem_sdiff] at hp
            rcases hp with rfl | rfl | hp
            · exact h5m
            · exact h7m
            · exact hp.1
          have hprod_le := Finset.prod_le_prod_of_subset_of_one_le' hsub
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
          have h5n : 5 ∉ insert 7 S := by simp [S]
          have h7n : 7 ∉ S := by simp [S]
          rw [Finset.prod_insert h5n, Finset.prod_insert h7n] at hprod_le
          omega
        have hbound_small : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
            (2 / 1 : ℝ) * (5 / 4) * (11 / 10 : ℝ) ^ 3 := by
          have hSb : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (11 / 10 : ℝ) ^ 3 := by
            have := prod_p_div_pred_bound S (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
              11 hS_ge11 (by decide)
            have h11 : ((11 : ℝ) / ((11 : ℝ) - 1)) ^ S.card ≤ (11 / 10 : ℝ) ^ 3 := by
              rw [show (11 : ℝ) / ((11 : ℝ) - 1) = 11 / 10 by norm_num]
              exact pow_le_pow_right₀ (by norm_num) hScard
            exact this.trans h11
          by_cases h5m : 5 ∈ n.primeFactors
          · have h7n : 7 ∉ n.primeFactors := fun h => hnot57 ⟨h5m, h⟩
            have hsub : n.primeFactors ⊆ {2, 5} ∪ S := by
              intro p hp; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
              by_cases h : p = 2 ∨ p = 5
              · left; exact h
              · right; refine ⟨hp, ?_⟩
                intro h'; rcases h' with rfl | rfl | rfl <;> simp_all
            have h1 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
                ∏ p ∈ ({2, 5} ∪ S), ((p : ℝ) / ((p : ℝ) - 1)) :=
              prod_le_prod_of_subset_ge_one hsub _ fun p hp => by
                have hp_gt : (1 : ℝ) < p := by
                  simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff] at hp
                  rcases hp with (rfl | rfl) | hp
                  · norm_num
                  · norm_num
                  · exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).one_lt
                rw [one_le_div (by linarith)]; linarith
            have hdisj : Disjoint ({2, 5} : Finset ℕ) S := by
              rw [Finset.disjoint_left]; intro p hp; simp [S]; rcases (by simpa using hp : p = 2 ∨ p = 5) with rfl | rfl <;> tauto
            rw [Finset.prod_union hdisj] at h1
            have h25 : ∏ p ∈ ({2, 5} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = (2 / 1 : ℝ) * (5 / 4) := by norm_num
            rw [h25] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hSb (by norm_num))
          · have hsub : n.primeFactors ⊆ {2, 7} ∪ S := by
              intro p hp; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
              by_cases h : p = 2 ∨ p = 7
              · left; exact h
              · right; refine ⟨hp, ?_⟩
                intro h'; rcases h' with rfl | rfl | rfl <;> simp_all
            have h1 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
                ∏ p ∈ ({2, 7} ∪ S), ((p : ℝ) / ((p : ℝ) - 1)) :=
              prod_le_prod_of_subset_ge_one hsub _ fun p hp => by
                have hp_gt : (1 : ℝ) < p := by
                  simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff] at hp
                  rcases hp with (rfl | rfl) | hp
                  · norm_num
                  · norm_num
                  · exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).one_lt
                rw [one_le_div (by linarith)]; linarith
            have hdisj : Disjoint ({2, 7} : Finset ℕ) S := by
              rw [Finset.disjoint_left]; intro p hp; simp [S]; rcases (by simpa using hp : p = 2 ∨ p = 7) with rfl | rfl <;> tauto
            rw [Finset.prod_union hdisj] at h1
            have h27 : ∏ p ∈ ({2, 7} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = (2 / 1 : ℝ) * (7 / 6) := by norm_num
            rw [h27] at h1
            have hmul : (2 / 1 : ℝ) * (7 / 6) * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤
                (2 / 1 : ℝ) * (7 / 6) * (11 / 10 : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left hSb (by norm_num)
            linarith
        exact ((sigma_div_le_prod_primeFactors n hn0).trans hbound_small).trans_lt (by norm_num)
    · -- `5 ∤ n ∧ 7 ∤ n`: split off `{2, 3}` (remaining primes ≥ 11)
      let S := n.primeFactors \ {2, 3}
      have hS_ge11 : ∀ p ∈ S, 11 ≤ p := by
        intro p hp
        simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp
        have hpr := Nat.prime_of_mem_primeFactors hp.1
        have hne5 : p ≠ 5 := by intro h; subst h; exact h5 (Nat.dvd_of_mem_primeFactors hp.1)
        have hne7 : p ≠ 7 := by intro h; subst h; exact h7 (Nat.dvd_of_mem_primeFactors hp.1)
        by_contra hlt; push Not at hlt
        interval_cases p <;> (try simp_all) <;> exact absurd hpr (by decide)
      by_cases hS2 : S.card ≤ 2
      · have hsplit : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
            ((2 / 1 : ℝ) * (3 / 2)) * ((11 / 10 : ℝ) ^ 2) := by
          have hsub : n.primeFactors ⊆ {2, 3} ∪ S := by
            intro p hp; simp only [S, Finset.mem_union, Finset.mem_sdiff]; tauto
          have h1 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
              ∏ p ∈ ({2, 3} ∪ S), ((p : ℝ) / ((p : ℝ) - 1)) :=
            prod_le_prod_of_subset_ge_one hsub _ fun p hp => by
              have hp_gt : (1 : ℝ) < p := by
                simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff] at hp
                rcases hp with (rfl | rfl) | hp
                · norm_num
                · norm_num
                · exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).one_lt
              rw [one_le_div (by linarith)]; linarith
          rw [Finset.prod_union Finset.disjoint_sdiff] at h1
          have h23 : ∏ p ∈ ({2, 3} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = (2 / 1 : ℝ) * (3 / 2) := by norm_num
          have hSb : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (11 / 10 : ℝ) ^ 2 := by
            have := prod_p_div_pred_bound S (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
              11 hS_ge11 (by decide)
            have h11 : ((11 : ℝ) / ((11 : ℝ) - 1)) ^ S.card ≤ (11 / 10 : ℝ) ^ 2 := by
              rw [show (11 : ℝ) / ((11 : ℝ) - 1) = 11 / 10 by norm_num]
              exact pow_le_pow_right₀ (by norm_num) hS2
            exact this.trans h11
          rw [h23] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hSb (by norm_num))
        exact ((sigma_div_le_prod_primeFactors n hn0).trans hsplit).trans_lt (by norm_num)
      · have hScard3 : S.card ≤ 3 := by
          by_contra h; have h4 : 4 ≤ S.card := by omega
          have h1 : 11 ^ 4 ≤ ∏ p ∈ S, p := (Nat.pow_le_pow_right (by decide) h4).trans
            (hprod_ge S 11 (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) hS_ge11)
          have h2' : ∏ p ∈ S, p ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset
              (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
          omega
        have hS2431 : 2431 ≤ ∏ p ∈ S, p := by
          have hc3 : S.card = 3 := by omega
          rw [Finset.card_eq_three] at hc3
          rcases hc3 with ⟨p1, p2, p3, h12, h13, h23, hset⟩
          have hp1 := hS_ge11 p1 (by rw [hset]; simp)
          have hp2 := hS_ge11 p2 (by rw [hset]; simp)
          have hp3 := hS_ge11 p3 (by rw [hset]; simp)
          have hpr1 := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (by rw [hset]; simp : p1 ∈ S)).1
          have hpr2 := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (by rw [hset]; simp : p2 ∈ S)).1
          have hpr3 := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (by rw [hset]; simp : p3 ∈ S)).1
          have hge17 : ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → 11 ≤ a → 11 ≤ b → 11 ≤ c →
              a < b → b < c → 2431 ≤ a * b * c := by
            intro a b c ha hb hc ha11 hb11 hc11 hab hbc
            have hb13 : 13 ≤ b := by
              by_contra hlt; push Not at hlt
              interval_cases b <;> (try omega) <;> exact absurd hb (by decide)
            have hc17 : 17 ≤ c := by
              by_contra hlt; push Not at hlt
              interval_cases c <;> (try omega) <;> exact absurd hc (by decide)
            calc 2431 = 11 * 13 * 17 := by norm_num
              _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha11 hb13) hc17
          rw [hset, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
          rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
            rcases lt_or_gt_of_ne h13 with h13' | h13' <;>
            rcases lt_or_gt_of_ne h23 with h23' | h23'
          · nlinarith [hge17 p1 p2 p3 hpr1 hpr2 hpr3 hp1 hp2 hp3 h12' h23']
          · nlinarith [hge17 p1 p3 p2 hpr1 hpr3 hpr2 hp1 hp3 hp2 h13' h23']
          · omega
          · nlinarith [hge17 p3 p1 p2 hpr3 hpr1 hpr2 hp3 hp1 hp2 h13' h12']
          · nlinarith [hge17 p2 p1 p3 hpr2 hpr1 hpr3 hp2 hp1 hp3 h12' h13']
          · omega
          · nlinarith [hge17 p2 p3 p1 hpr2 hpr3 hpr1 hp2 hp3 hp1 h23' h13']
          · nlinarith [hge17 p3 p2 p1 hpr3 hpr2 hpr1 hp3 hp2 hp1 h23' h12']
        have hnot23 : ¬ (2 ∈ n.primeFactors ∧ 3 ∈ n.primeFactors) := by
          rintro ⟨h2m, h3m⟩
          have hsub : insert 2 (insert 3 S) ⊆ n.primeFactors := by
            intro p hp; simp only [S, Finset.mem_insert, Finset.mem_sdiff] at hp
            rcases hp with rfl | rfl | hp
            · exact h2m
            · exact h3m
            · exact hp.1
          have hprod_le := Finset.prod_le_prod_of_subset_of_one_le' hsub
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
          rw [Finset.prod_insert (by simp [S]), Finset.prod_insert (by simp [S])] at hprod_le
          omega
        have hSb : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (11 / 10 : ℝ) ^ 3 := by
          have := prod_p_div_pred_bound S (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
            11 hS_ge11 (by decide)
          have h11 : ((11 : ℝ) / ((11 : ℝ) - 1)) ^ S.card ≤ (11 / 10 : ℝ) ^ 3 := by
            rw [show (11 : ℝ) / ((11 : ℝ) - 1) = 11 / 10 by norm_num]
            exact pow_le_pow_right₀ (by norm_num) hScard3
          exact this.trans h11
        have hbound_small : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 2 * (11 / 10 : ℝ) ^ 3 := by
          by_cases h2m : 2 ∈ n.primeFactors
          · have h3n : 3 ∉ n.primeFactors := fun h => hnot23 ⟨h2m, h⟩
            have hsub : n.primeFactors ⊆ insert 2 S := by
              intro p hp; simp only [S, Finset.mem_insert, Finset.mem_sdiff]
              by_cases h : p = 2
              · left; exact h
              · right; refine ⟨hp, ?_⟩; intro h'; rcases (by simpa using h' : p = 2 ∨ p = 3) with rfl | rfl <;> simp_all
            have h1 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
                ∏ p ∈ insert 2 S, ((p : ℝ) / ((p : ℝ) - 1)) :=
              prod_le_prod_of_subset_ge_one hsub _ fun p hp => by
                have hp_gt : (1 : ℝ) < p := by
                  simp only [S, Finset.mem_insert, Finset.mem_sdiff] at hp
                  rcases hp with rfl | hp
                  · norm_num
                  · exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).one_lt
                rw [one_le_div (by linarith)]; linarith
            rw [Finset.prod_insert (by simp [S])] at h1
            have h2v : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
            rw [h2v] at h1
            linarith
          · have hsub : n.primeFactors ⊆ insert 3 S := by
              intro p hp; simp only [S, Finset.mem_insert, Finset.mem_sdiff]
              by_cases h : p = 3
              · left; exact h
              · right; refine ⟨hp, ?_⟩; intro h'; rcases (by simpa using h' : p = 2 ∨ p = 3) with rfl | rfl <;> simp_all
            have h1 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
                ∏ p ∈ insert 3 S, ((p : ℝ) / ((p : ℝ) - 1)) :=
              prod_le_prod_of_subset_ge_one hsub _ fun p hp => by
                have hp_gt : (1 : ℝ) < p := by
                  simp only [S, Finset.mem_insert, Finset.mem_sdiff] at hp
                  rcases hp with rfl | hp
                  · norm_num
                  · exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).one_lt
                rw [one_le_div (by linarith)]; linarith
            rw [Finset.prod_insert (by simp [S])] at h1
            have h3v : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
            rw [h3v] at h1
            have hnn : 0 ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := Finset.prod_nonneg (fun p hp => by
              have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_lt
              positivity)
            linarith
        exact ((sigma_div_le_prod_primeFactors n hn0).trans hbound_small).trans_lt (by norm_num)

lemma sigma_lt_381_of_lt_10080 (n : ℕ) (hlo : 5040 < n) (hhi : n < 10080) :
    (σ 1 n : ℝ) < (381 : ℝ) / 100 * n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← div_lt_iff₀ hnpos]
  by_cases h3042 : 30 ∣ n ∨ 42 ∣ n
  · exact sigma_lt_381_of_30_or_42 n hlo hhi h3042
  · exact sigma_lt_381_of_not_30_42 n hhi (by omega) h3042

/-- Main theorem: Robin's inequality holds for ALL `5040 < n < 131072` (even without the `ω(n) ≥ 4` restriction!). -/
theorem robin_interval_5040_131072 (n : ℕ) (hlo : 5040 < n) (hhi : n < 131072) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  by_cases h10080 : n < 10080
  · have h1 := sigma_lt_381_of_lt_10080 n hlo h10080
    have h2 := robin_threshold_5041 n hlo
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h3 : (381 : ℝ) / 100 * n < exp eulerMascheroniConstant * n * log (log n) := by
      have := mul_lt_mul_of_pos_right h2 hnpos
      linarith
    exact h1.trans h3
  · exact robin_ge_10080 n (by omega) (by omega)

end RobinCAEngine
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H2 :=
  fun n hlo hhi _ => RobinCAEngine.robin_interval_5040_131072 n hlo hhi
