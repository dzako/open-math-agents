import OMAStatements.S_oeis_a271480
import Mathlib

/-!
# A271480: Dimension of n-qubit subspace H^{MPS}_{2,n} for bond dimension 2.

Source: https://oeis.org/A271480

The entry records the following conjectures (Colin Barker, Apr 26 2016):
  (F1) a(n) = (93+3*(-1)^n+88*n+4*n^2+8*n^3+2*n^4)/96
  (F2) a(n) = 4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6) for n>5
  (F3) G.f.: (1-2*x+x^2+2*x^3-x^4) / ((1-x)^5*(1+x)).

The sequence is taken to be the one given by the closed form (F1) (the division is exact);
the theorem states that the recurrence (F2) and the generating function (F3) describe this
same sequence, (F3) being stated after multiplying by its denominator.

Everything is done over the integers: no rational or real arithmetic is used.
-/

/-! ## Block 1: divisibility by 96 -/

namespace A271480

/-- The numerator of the A271480 formula. -/
private def num (n : Nat) : Int :=
  93 + 3 * (-1 : Int) ^ n + 88 * (n : Int) + 4 * (n : Int) ^ 2
    + 8 * (n : Int) ^ 3 + 2 * (n : Int) ^ 4

/-- Shifting the exponent by 12 leaves (-1) ^ n unchanged. -/
private lemma sign_shift (m : Nat) : (-1 : Int) ^ (m + 12) = (-1 : Int) ^ m := by
  have h12 : (-1 : Int) ^ 12 = 1 := by norm_num
  rw [pow_add, h12, mul_one]

/-- Shifting n by 12 adds an explicit multiple of 96 to the numerator. -/
private lemma num_shift (m : Nat) :
    num (m + 12) =
      num m + 96 * ((m : Int) ^ 3 + 21 * (m : Int) ^ 2 + 181 * (m : Int) + 593) := by
  have hsign : (-1 : Int) ^ (m + 12) = (-1 : Int) ^ m := sign_shift m
  simp only [num]
  rw [hsign]
  push_cast
  ring

/-- The twelve base cases n = 0, ..., 11. -/
private lemma num_base (k : Nat) (hk : k < 12) : (96 : Int) ∣ num k := by
  interval_cases k <;> norm_num [num]

/-- The numerator is always divisible by 96. -/
private lemma num_dvd (n : Nat) : (96 : Int) ∣ num n := by
  refine Nat.strongRecOn n ?_
  intro j ih
  by_cases hj : j < 12
  . exact num_base j hj
  . obtain hm : exists m : Nat, j = m + 12 := ⟨j - 12, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    have hlt : m < m + 12 := by omega
    obtain ⟨c, hc⟩ := ih m hlt
    rw [num_shift m, hc]
    exact ⟨c + ((m : Int) ^ 3 + 21 * (m : Int) ^ 2 + 181 * (m : Int) + 593), by ring⟩

/-- Block 1 of A271480: 96 divides the numerator for every natural number n. -/
lemma divisibility (n : Nat) :
    (96 : Int) ∣ (93 + 3 * (-1) ^ n + 88 * (n : Int) + 4 * (n : Int) ^ 2
      + 8 * (n : Int) ^ 3 + 2 * (n : Int) ^ 4) := by
  simpa only [num] using num_dvd n

end A271480

/-! ## Block 2: the recurrence and the generating function -/

namespace OMA.A271480Proof

open OMA.S_oeis_a271480 PowerSeries

/-- The numerator of the closed form (F1). -/
private def N (n : ℕ) : ℤ :=
  93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4

/-- Clearing the division: 96 times the term is the numerator. -/
private theorem a_mul_96 (n : ℕ) : a n * 96 = N n := by
  have ha : a n = N n / 96 := rfl
  rw [ha, mul_comm]
  exact Int.mul_ediv_cancel' (A271480.divisibility n)

/-- Shifting the exponent of -1 by a subtraction. -/
private theorem neg_one_pow_sub {p q : ℕ} (h : q ≤ p) :
    (-1 : ℤ) ^ (p - q) = (-1) ^ p * (-1) ^ q := by
  have hbb : (-1 : ℤ) ^ q * (-1) ^ q = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-1 : ℤ) ^ (p - q)
      = (-1) ^ (p - q) * ((-1) ^ q * (-1) ^ q) := by rw [hbb, mul_one]
    _ = ((-1) ^ (p - q) * (-1) ^ q) * (-1) ^ q := by ring
    _ = (-1) ^ (p - q + q) * (-1) ^ q := by rw [pow_add]
    _ = (-1) ^ p * (-1) ^ q := by rw [Nat.sub_add_cancel h]

/-- The numerator satisfies the order-six recurrence. -/
private theorem B_rec (n : ℕ) (hn : 6 ≤ n) :
    N n =
      4 * N (n - 1) - 5 * N (n - 2) + 5 * N (n - 4)
        - 4 * N (n - 5) + N (n - 6) := by
  have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have e2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have e4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  have e5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
  have e6 : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
  have h2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h4 : (-1 : ℤ) ^ 4 = 1 := by norm_num
  have h5 : (-1 : ℤ) ^ 5 = -1 := by norm_num
  have h6 : (-1 : ℤ) ^ 6 = 1 := by norm_num
  have g1 : (-1 : ℤ) ^ (n - 1) = -((-1) ^ n) := by
    rw [neg_one_pow_sub (by omega : 1 ≤ n), pow_one, mul_neg, mul_one]
  have g2 : (-1 : ℤ) ^ (n - 2) = (-1) ^ n := by
    rw [neg_one_pow_sub (by omega : 2 ≤ n), h2, mul_one]
  have g4 : (-1 : ℤ) ^ (n - 4) = (-1) ^ n := by
    rw [neg_one_pow_sub (by omega : 4 ≤ n), h4, mul_one]
  have g5 : (-1 : ℤ) ^ (n - 5) = -((-1) ^ n) := by
    rw [neg_one_pow_sub (by omega : 5 ≤ n), h5, mul_neg, mul_one]
  have g6 : (-1 : ℤ) ^ (n - 6) = (-1) ^ n := by
    rw [neg_one_pow_sub (by omega : 6 ≤ n), h6, mul_one]
  simp only [N, e1, e2, e4, e5, e6, g1, g2, g4, g5, g6]
  ring

/-- The recurrence for the sequence itself. -/
private theorem a_rec (n : ℕ) (hn : 5 < n) :
    a n = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6) := by
  have h6 : 6 ≤ n := hn
  have h96 : (96 : ℤ) ≠ 0 := by norm_num
  have key : a n * 96 =
      (4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6)) * 96 := by
    calc a n * 96 = N n := a_mul_96 n
      _ = 4 * N (n - 1) - 5 * N (n - 2) + 5 * N (n - 4)
            - 4 * N (n - 5) + N (n - 6) := B_rec n h6
      _ = 4 * (a (n - 1) * 96) - 5 * (a (n - 2) * 96) + 5 * (a (n - 4) * 96)
            - 4 * (a (n - 5) * 96) + a (n - 6) * 96 := by
            rw [a_mul_96 (n - 1), a_mul_96 (n - 2), a_mul_96 (n - 4), a_mul_96 (n - 5),
              a_mul_96 (n - 6)]
      _ = (4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6)) * 96 := by
            ring
  exact mul_right_cancel₀ h96 key

/-- Coefficients of the denominator (1 - X)^5 * (1 + X). -/
private def q : ℕ → ℤ
  | 0 => 1
  | 1 => -4
  | 2 => 5
  | 3 => 0
  | 4 => -5
  | 5 => 4
  | 6 => -1
  | _ => 0

/-- Coefficients of the numerator 1 - 2X + X^2 + 2X^3 - X^4. -/
private def t : ℕ → ℤ
  | 0 => 1
  | 1 => -2
  | 2 => 1
  | 3 => 2
  | 4 => -1
  | _ => 0

private lemma C_eq_intCast (z : ℤ) : PowerSeries.C z = ((z : ℤ) : PowerSeries ℤ) := by simp

private lemma sum_C_eq (s : Finset ℕ) (f : ℕ → ℤ) (g : ℕ → PowerSeries ℤ) :
    (∑ k ∈ s, PowerSeries.C (f k) * g k) = ∑ k ∈ s, ((f k : ℤ) : PowerSeries ℤ) * g k := by
  exact Finset.sum_congr rfl fun k _ => by rw [C_eq_intCast]

/-- The denominator expanded as a finite sum of monomials. -/
private theorem hfac :
    ((1 - X : PowerSeries ℤ) ^ 5 * (1 + X)) =
      ∑ k ∈ Finset.range 7, PowerSeries.C (q k) * X ^ k := by
  rw [sum_C_eq]
  have hp : ((1 - Polynomial.X : Polynomial ℤ) ^ 5 * (1 + Polynomial.X)) =
      (∑ k ∈ Finset.range 7, Polynomial.C (q k) * Polynomial.X ^ k) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [q]
    ring
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hp
  simp only [map_sum, map_mul, map_pow, map_add, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at h
  norm_num at h
  exact h

/-- Coefficients of the product with the denominator. -/
private theorem coeff_mul_sum (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk a * ∑ k ∈ Finset.range 7, PowerSeries.C (q k) * X ^ k)
      = ∑ k ∈ Finset.range 7, q k * (if k ≤ n then a (n - k) else 0) := by
  rw [Finset.mul_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show PowerSeries.mk a * (PowerSeries.C (q k) * X ^ k)
        = PowerSeries.C (q k) * (PowerSeries.mk a * X ^ k) by
      rw [← mul_assoc, mul_comm (PowerSeries.mk a) (PowerSeries.C (q k)), mul_assoc]]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]

/-- The seven-term sum, for n >= 6. -/
private theorem sum7 (n : ℕ) (hn : 6 ≤ n) :
    (∑ k ∈ Finset.range 7, q k * (if k ≤ n then a (n - k) else 0)) =
      a n - (4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, q]
  rw [if_pos (by omega : 0 ≤ n), if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
    if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n), if_pos (by omega : 5 ≤ n),
    if_pos (by omega : 6 ≤ n)]
  simp only [Nat.sub_zero]
  ring

/-- The right-hand side has no coefficients beyond degree four. -/
private theorem coeff_target_zero {n : ℕ} (hn : 5 ≤ n) :
    PowerSeries.coeff n (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  rw [two_mul, two_mul]
  simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, h0, h1, h2, h3, h4]

/-- The low-degree coefficients of the product. -/
private theorem sum7_small (n : ℕ) (hn : n < 6) :
    (∑ k ∈ Finset.range 7, q k * (if k ≤ n then a (n - k) else 0)) =
      PowerSeries.coeff n (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) := by
  rw [two_mul, two_mul]
  interval_cases n <;>
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, q, a, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]

/-- A271480: the conjectured recurrence (F2) and generating function (F3) agree with the
closed form (F1). -/
theorem result : type_of% @OMA.S_oeis_a271480.main := by
  refine ⟨fun n hn => a_rec n hn, ?_⟩
  ext n
  rw [hfac, coeff_mul_sum]
  by_cases hn : n < 6
  · exact sum7_small n hn
  · have hn6 : 6 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    rw [sum7 n hn6, coeff_target_zero h5]
    rw [a_rec n (by omega)]
    ring

end OMA.A271480Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main := OMA.A271480Proof.result
-- verified: Lean 4.33.1 + Mathlib, zero errors
-- resubmit 2026-12-06
