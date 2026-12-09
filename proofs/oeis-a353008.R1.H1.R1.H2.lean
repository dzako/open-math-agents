import OMAReductions.R_oeis_a353008_R1_H1_R1

-- Step oeis-a353008.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a353008.R1.H1.R1
-- Credit: @shingokmg

open OMA.S_oeis_a353008 OMA.R_oeis_a353008_R1_H1_R1

private lemma coprime_pow_pow {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ e) (q ^ f) :=
  ((Nat.coprime_primes hp hq).2 hne).pow e f

private lemma witness_20 : IsWitness 20 3307 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (3307 : ℕ) ^ 2 + 1 = 2 * 5 ^ 4 * 13 * 673 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp673 : Nat.Prime 673 := by norm_num
  have hc1 : Nat.Coprime 2 (5 ^ 4) := by norm_num
  have hc2 : Nat.Coprime (2 * 5 ^ 4) 13 := by norm_num
  have hc3 : Nat.Coprime (2 * 5 ^ 4 * 13) 673 := by norm_num
  rw [hc3.card_divisors_mul, hc2.card_divisors_mul, hc1.card_divisors_mul,
    card_divisors_prime hp2, card_divisors_prime_pow hp5,
    card_divisors_prime hp13, card_divisors_prime hp673]

private lemma witness_21 : IsWitness 21 92682 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (92682 : ℕ) ^ 2 + 1 = 5 ^ 6 * 13 ^ 2 * 3253 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp3253 : Nat.Prime 3253 := by norm_num
  have hc1 : Nat.Coprime (5 ^ 6) (13 ^ 2) := coprime_pow_pow hp5 hp13 (by decide)
  have hc2 : Nat.Coprime (5 ^ 6 * 13 ^ 2) 3253 :=
    (coprime_pow_prime hp5 hp3253 (by decide)).mul_left (coprime_pow_prime hp13 hp3253 (by decide))
  rw [hc2.card_divisors_mul, hc1.card_divisors_mul,
    card_divisors_prime_pow hp5, card_divisors_prime_pow hp13,
    card_divisors_prime hp3253]

private lemma witness_22 : IsWitness 22 3626068 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (3626068 : ℕ) ^ 2 + 1 = 5 ^ 10 * 37 * 36389 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := by norm_num
  have hp37 : Nat.Prime 37 := by norm_num
  have hp36389 : Nat.Prime 36389 := by norm_num
  have hc1 : Nat.Coprime (5 ^ 10) 37 := coprime_pow_prime hp5 hp37 (by decide)
  have hc2 : Nat.Coprime (5 ^ 10 * 37) 36389 :=
    (coprime_pow_prime hp5 hp36389 (by decide)).mul_left (coprime_prime_prime hp37 hp36389 (by decide))
  rw [hc2.card_divisors_mul, hc1.card_divisors_mul,
    card_divisors_prime_pow hp5, card_divisors_prime hp37,
    card_divisors_prime hp36389]

private lemma witness_25 : IsWitness 25 313932 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (313932 : ℕ) ^ 2 + 1 = 5 ^ 4 * 13 ^ 4 * 5521 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp5521 : Nat.Prime 5521 := by norm_num
  have hc1 : Nat.Coprime (5 ^ 4) (13 ^ 4) := coprime_pow_pow hp5 hp13 (by decide)
  have hc2 : Nat.Coprime (5 ^ 4 * 13 ^ 4) 5521 :=
    (coprime_pow_prime hp5 hp5521 (by decide)).mul_left (coprime_pow_prime hp13 hp5521 (by decide))
  rw [hc2.card_divisors_mul, hc1.card_divisors_mul,
    card_divisors_prime_pow hp5, card_divisors_prime_pow hp13,
    card_divisors_prime hp5521]

private lemma witness_26 : IsWitness 26 367467682 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (367467682 : ℕ) ^ 2 + 1 = 5 ^ 12 * 11329 * 48821 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := by norm_num
  have hp11329 : Nat.Prime 11329 := by norm_num
  have hp48821 : Nat.Prime 48821 := by norm_num
  have hc1 : Nat.Coprime (5 ^ 12) 11329 := coprime_pow_prime hp5 hp11329 (by decide)
  have hc2 : Nat.Coprime (5 ^ 12 * 11329) 48821 :=
    (coprime_pow_prime hp5 hp48821 (by decide)).mul_left (coprime_prime_prime hp11329 hp48821 (by decide))
  rw [hc2.card_divisors_mul, hc1.card_divisors_mul,
    card_divisors_prime_pow hp5, card_divisors_prime hp11329,
    card_divisors_prime hp48821]

private lemma witness_28 : IsWitness 28 1311432 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (1311432 : ℕ) ^ 2 + 1 = 5 ^ 6 * 13 * 821 * 10313 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp821 : Nat.Prime 821 := by norm_num
  have hp10313 : Nat.Prime 10313 := by norm_num
  have hc1 : Nat.Coprime (5 ^ 6) 13 := coprime_pow_prime hp5 hp13 (by decide)
  have hc2 : Nat.Coprime (5 ^ 6 * 13) 821 :=
    (coprime_pow_prime hp5 hp821 (by decide)).mul_left (coprime_prime_prime hp13 hp821 (by decide))
  have hc3 : Nat.Coprime (5 ^ 6 * 13 * 821) 10313 :=
    ((coprime_pow_prime hp5 hp10313 (by decide)).mul_left
      (coprime_prime_prime hp13 hp10313 (by decide))).mul_left
      (coprime_prime_prime hp821 hp10313 (by decide))
  rw [hc3.card_divisors_mul, hc2.card_divisors_mul, hc1.card_divisors_mul,
    card_divisors_prime_pow hp5, card_divisors_prime hp13,
    card_divisors_prime hp821, card_divisors_prime hp10313]

theorem OMA.solution : OMA.R_oeis_a353008_R1_H1_R1.H2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3307, witness_20⟩
  · exact ⟨92682, witness_21⟩
  · exact ⟨3626068, witness_22⟩
  · exact ⟨313932, witness_25⟩
  · exact ⟨367467682, witness_26⟩
  · exact ⟨1311432, witness_28⟩
