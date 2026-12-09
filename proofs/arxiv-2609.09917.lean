import OMAStatements.S_arxiv_2609_09917
import Mathlib

namespace OMA.P_arxiv_2609_09917

open Finset

theorem rev (a b k : ℕ) (hb : 0 < b) (hk : k ≤ 2 * a + 3) :
    ((2 * b + k - 1).choose k : ℤ) * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ) =
      ((2 * a + 2 * b + 2).choose (2 * b - 1) : ℤ) * ((2 * a + 3).choose k : ℤ) := by
  have e1 : 2 * b + k - 1 = (2 * b - 1) + k := by omega
  have e2 : 2 * a + 2 * b + 2 - (2 * b - 1) = 2 * a + 3 := by omega
  rw [e1]
  have h := Nat.choose_mul (n := 2 * a + 2 * b + 2) (k := (2 * b - 1) + k) (s := 2 * b - 1)
    (by omega)
  rw [Nat.add_sub_cancel_left, e2] at h
  have h' : ((2 * b - 1) + k).choose k * (2 * a + 2 * b + 2).choose ((2 * b - 1) + k) =
      (2 * a + 2 * b + 2).choose (2 * b - 1) * (2 * a + 3).choose k := by
    rw [mul_comm, ← Nat.choose_symm_add]; exact h
  exact_mod_cast h'

theorem two_choose (j : ℕ) : ((j + 2).choose 2 : ℤ) * 2 = ((j : ℤ) + 2) * ((j : ℤ) + 1) := by
  have h : (j + 2).choose 2 * 2 = (j + 2) * (j + 1) := by
    rw [Nat.choose_two_right, show j + 2 - 1 = j + 1 by omega, Nat.div_mul_cancel]
    rw [mul_comm]; exact (Nat.even_mul_succ_self (j + 1)).two_dvd
  have := congrArg (Nat.cast (R := ℤ)) h
  push_cast at this
  linarith

theorem alt_pow (M j : ℕ) (h : j < M) :
    ∑ k ∈ range (M + 1), (-1 : ℤ) ^ (M - k) * (M.choose k : ℤ) * (k : ℤ) ^ j = 0 := by
  have h1 := fwdDiff_iter_eq_sum_shift (h := (1 : ℤ)) (fun r : ℤ => r ^ j) M 0
  have h2 := congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0
  rw [h1] at h2
  simpa [smul_eq_mul] using h2

theorem sign (a k : ℕ) (hk : k ≤ 2 * a) :
    (-1 : ℤ) ^ (2 * a + 3 - k) = -(-1) ^ k := by
  have hxy : (-1 : ℤ) ^ (2 * a + 3 - k) * (-1) ^ k = -1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact Odd.neg_one_pow ⟨a + 1, by ring⟩
  have hy : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-((-1 : ℤ) ^ (2 * a + 3 - k))) * hy + (-1 : ℤ) ^ k * hxy

theorem inner_rhs (a : ℕ) :
    ∑ k ∈ range (2 * a + 1),
      ((2 * a + 3).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) * (-1) ^ k = 1 := by
  set M := 2 * a + 3 with hM
  have hpoly : ∑ k ∈ range (M + 1), (-1 : ℤ) ^ (M - k) * (M.choose k : ℤ) *
      ((k : ℤ) ^ 2 - (4 * a + 3) * k + (2 * a + 2) * (2 * a + 1)) = 0 := by
    have s0 := alt_pow M 0 (by omega)
    have s1 := alt_pow M 1 (by omega)
    have s2 := alt_pow M 2 (by omega)
    have : ∑ k ∈ range (M + 1), (-1 : ℤ) ^ (M - k) * (M.choose k : ℤ) *
        ((k : ℤ) ^ 2 - (4 * a + 3) * k + (2 * a + 2) * (2 * a + 1)) =
        ∑ k ∈ range (M + 1), (-1 : ℤ) ^ (M - k) * (M.choose k : ℤ) * (k : ℤ) ^ 2
        - (4 * a + 3) * ∑ k ∈ range (M + 1), (-1 : ℤ) ^ (M - k) * (M.choose k : ℤ) * (k : ℤ) ^ 1
        + (2 * a + 2) * (2 * a + 1) *
          ∑ k ∈ range (M + 1), (-1 : ℤ) ^ (M - k) * (M.choose k : ℤ) * (k : ℤ) ^ 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, s0, s1, s2]; ring
  rw [hM, show 2 * a + 3 + 1 = 2 * a + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
    sum_range_succ] at hpoly
  have t1 : (2 * a + 3 - (2 * a + 1 + 1 + 1)) = 0 := by omega
  rw [t1] at hpoly
  have hlast : ((2 * a + 1 + 1 + 1 : ℕ) : ℤ) ^ 2 - (4 * a + 3) * ((2 * a + 1 + 1 + 1 : ℕ) : ℤ)
      + (2 * a + 2) * (2 * a + 1) = 2 := by push_cast; ring
  have hm1 : ((2 * a + 1 + 1 : ℕ) : ℤ) ^ 2 - (4 * a + 3) * ((2 * a + 1 + 1 : ℕ) : ℤ)
      + (2 * a + 2) * (2 * a + 1) = 0 := by push_cast; ring
  have hm2 : ((2 * a + 1 : ℕ) : ℤ) ^ 2 - (4 * a + 3) * ((2 * a + 1 : ℕ) : ℤ)
      + (2 * a + 2) * (2 * a + 1) = 0 := by push_cast; ring
  rw [hlast, hm1, hm2, Nat.choose_self] at hpoly
  simp only [pow_zero, mul_zero, add_zero, Nat.cast_one, one_mul, mul_one] at hpoly
  have hterm : ∀ k ∈ range (2 * a + 1),
      (-1 : ℤ) ^ (2 * a + 3 - k) * ((2 * a + 3).choose k : ℤ) *
        ((k : ℤ) ^ 2 - (4 * a + 3) * k + (2 * a + 2) * (2 * a + 1)) =
      -2 * (((2 * a + 3).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) * (-1) ^ k) := by
    intro k hk
    have hk' : k ≤ 2 * a := by have := mem_range.mp hk; omega
    rw [sign a k hk']
    have hc : ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) * 2 =
        ((2 * a - k : ℕ) + 2 : ℤ) * ((2 * a - k : ℕ) + 1 : ℤ) := by
      rw [show 2 + (2 * a - k) = (2 * a - k) + 2 by ring, Nat.choose_symm_add]
      exact two_choose _
    rw [Nat.cast_sub hk'] at hc
    push_cast at hc
    linear_combination (((2 * a + 3).choose k : ℤ) * (-1 : ℤ) ^ k) * hc
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hpoly
  linarith

end OMA.P_arxiv_2609_09917

open Finset OMA.P_arxiv_2609_09917 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := by
  intro a b ha hb
  set c : ℤ := ((2 * a + 2 * b + 2).choose (2 * b - 1) : ℤ)
  have hR : ∑ k ∈ range (2 * a + 1),
      ((2 * b + k - 1).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ) = c := by
    have : ∀ k ∈ range (2 * a + 1),
        ((2 * b + k - 1).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) *
          (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ) =
        c * (((2 * a + 3).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) * (-1) ^ k) := by
      intro k hk
      have hk' : k ≤ 2 * a + 3 := by have := mem_range.mp hk; omega
      have := rev a b k hb hk'
      linear_combination ((2 + (2 * a - k)).choose (2 * a - k) * (-1 : ℤ) ^ k) * this
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, inner_rhs, mul_one]
  have hL : ∑ k ∈ range 3,
      ((2 * b + k - 1).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ) = c := by
    have : ∀ k ∈ range 3,
        ((2 * b + k - 1).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) *
          (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ) =
        c * (((2 * a + 3).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) * (-1) ^ k) := by
      intro k hk
      have hk' : k ≤ 2 * a + 3 := by have := mem_range.mp hk; omega
      have := rev a b k hb hk'
      linear_combination ((2 * a + (2 - k)).choose (2 - k) * (-1 : ℤ) ^ k) * this
    have h1 : ((2 * a + 2).choose 2 : ℤ) * 2 = (2 * a + 2) * (2 * a + 1) := by
      have := two_choose (2 * a); push_cast at this; linarith
    have h2 : ((2 * a + 3).choose 2 : ℤ) * 2 = (2 * a + 3) * (2 * a + 2) := by
      have := two_choose (2 * a + 1)
      rw [show 2 * a + 1 + 2 = 2 * a + 3 by ring] at this; push_cast at this; linarith
    have hin : ∑ k ∈ range 3, ((2 * a + 3).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ)
        * (-1) ^ k = 1 := by
      simp only [sum_range_succ, sum_range_zero, zero_add]
      norm_num [Nat.choose_one_right]
      push_cast
      nlinarith [h1, h2]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hin, mul_one]
  rw [hL, hR]
