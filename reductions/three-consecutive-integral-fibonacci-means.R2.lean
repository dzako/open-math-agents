import OMAStatements.S_three_consecutive_integral_fibonacci_means

/-!
For an odd index m = pq and p prime at least seven, the test modulo p
can be made at one of two indices determined by the gap d = |p-q|.
The cofactor q can be composite. In particular a pair of primes close to
each other needs only Fibonacci numbers up to their gap plus three.
-/

namespace OMA.R_three_consecutive_integral_fibonacci_means_R2

def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → 7 ≤ p → Odd q →
    let d := (q-p)+(p-q)
    ((p*q+2).fib : ZMod p) =
      ((if ((p % 5 = 1 ∨ p % 5 = 4) ↔ p ≤ q) then d+3 else (d-3)+(3-d)).fib : ZMod p)

def H2 : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ i ≤ 2, ∀ p e : ℕ, p.Prime → p^e ∣ n+i →
    let q := (n+i)/p
    let d := (q-p)+(p-q)
    if e = 1 ∧ 7 ≤ p ∧ Odd q then
      ((if ((p % 5 = 1 ∨ p % 5 = 4) ↔ p ≤ q) then d+3 else (d-3)+(3-d)).fib : ZMod p) = 1
    else p^e ∣ (n+i+2).fib - 1

open OMA.S_three_consecutive_integral_fibonacci_means

private theorem mean_iff (m : ℕ) :
    HasIntegralFibonacciMean m ↔ 0 < m ∧ m ∣ m.succ.succ.fib - 1 := by
  have rangeEq : Finset.Icc 1 m = (Finset.range (m + 1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have sumEq := Nat.fib_succ_eq_succ_sum (m + 1)
  rw [← Finset.sum_erase_add (Finset.range (m + 1)) Nat.fib (by simp : 0 ∈ Finset.range (m + 1)),
    Nat.fib_zero, add_zero, ← rangeEq] at sumEq
  have fibEq : (∑ k ∈ Finset.Icc 1 m, Nat.fib k) = m.succ.succ.fib - 1 := by
    change (∑ k ∈ Finset.Icc 1 m, Nat.fib k) = (m + 1 + 1).fib - 1
    omega
  rw [HasIntegralFibonacciMean, fibEq]

private theorem cast_iff (m p : ℕ) :
    ((m+2).fib : ZMod p) = 1 ↔ p ∣ (m+2).fib - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.fib_pos.mpr (by omega)),
    Nat.cast_one, sub_eq_zero]

private theorem criterion (gap : H1) (m : ℕ) (pos : 0 < m) :
    HasIntegralFibonacciMean m ↔ ∀ p e : ℕ, p.Prime → p^e ∣ m →
      let q := m/p
      let d := (q-p)+(p-q)
      if e = 1 ∧ 7 ≤ p ∧ Odd q then
        ((if ((p % 5 = 1 ∨ p % 5 = 4) ↔ p ≤ q) then d+3 else (d-3)+(3-d)).fib : ZMod p) = 1
      else p^e ∣ (m+2).fib - 1 := by
  rw [mean_iff, and_iff_right pos, Nat.dvd_iff_prime_pow_dvd_dvd]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro e
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hd
  dsimp only
  split
  · next h =>
      obtain ⟨rfl, size, odd⟩ := h
      rw [pow_one] at hd ⊢
      have g := gap p (m/p) hp size odd
      rw [Nat.mul_div_cancel' hd] at g
      rw [← cast_iff m p, g]
  · rfl

theorem main : H1 → H2 → type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main := by
  rintro gap ⟨n, pos, verify⟩
  have all (i : ℕ) (hi : i ≤ 2) : HasIntegralFibonacciMean (n+i) :=
    (criterion gap _ (by omega)).mpr (verify i hi)
  exact ⟨n, pos, all 0 (by decide), all 1 (by decide), all 2 (by decide)⟩

theorem necessary (gap : H1) (h : type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main) :
    H2 := by
  obtain ⟨n, pos, a, b, c⟩ := h
  refine ⟨n, pos, ?_⟩
  intro i hi
  apply (criterion gap _ (by omega)).mp
  interval_cases i <;> assumption

end OMA.R_three_consecutive_integral_fibonacci_means_R2
