import OMAStatements.S_arxiv_2008_13149
import Mathlib

namespace OMA.P13149

open Finset

lemma geomA (η z : ℂ) (N : ℕ) (hη : η ^ N = -1) :
    (1 - η * z) * ∑ m ∈ range N, (η * z) ^ m = 1 + z ^ N := by
  rw [mul_neg_geom_sum, mul_pow, hη]; ring

lemma keyfrac (η z : ℂ) (N : ℕ) (hη : η ^ N = -1) (hz : z ^ N ≠ -1) :
    (1 + z ^ N) / ((1 - η * z) * (1 - η⁻¹ * z)) =
      (∑ m ∈ range N, (η * z) ^ m) * (∑ l ∈ range N, (η⁻¹ * z) ^ l) / (1 + z ^ N) := by
  have hc : (1 + z ^ N) ≠ 0 := by
    intro h; apply hz; linear_combination h
  have h1 := geomA η z N hη
  have h2 := geomA η⁻¹ z N (by rw [inv_pow, hη]; norm_num)
  have hA : (1 - η * z) ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact hc h1.symm
  have hB : (1 - η⁻¹ * z) ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; exact hc h2.symm
  rw [div_eq_div_iff (mul_ne_zero hA hB) hc]
  linear_combination (-((1 - η⁻¹ * z) * ∑ l ∈ range N, (η⁻¹ * z) ^ l)) * h1 + (-(1 + z ^ N)) * h2

lemma charsum (x : ℂ) (N d : ℕ) (hx : x ^ (2 * N) = 1) (hd : x ^ (2 * d) ≠ 1) :
    ∑ k ∈ range N, (x ^ (2 * k + 1)) ^ d = 0 := by
  have h : ∀ k, (x ^ (2 * k + 1)) ^ d = x ^ d * (x ^ (2 * d)) ^ k := by
    intro k; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  simp_rw [h]
  rw [← mul_sum, geom_sum_eq hd, ← pow_mul, show 2 * d * N = 2 * N * d by ring, pow_mul, hx,
    one_pow, sub_self, zero_div, mul_zero]

lemma charsum2 (q : ℂ) (N m l : ℕ) (hq : IsPrimitiveRoot q (2 * N)) (hm : m < N) (hl : l < N) :
    ∑ k ∈ range N, (q ^ (2 * k + 1)) ^ m * ((q ^ (2 * k + 1))⁻¹) ^ l =
      if m = l then (N : ℂ) else 0 := by
  have hN : 0 < N := by omega
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hx : q ^ (2 * N) = 1 := hq.pow_eq_one
  have hne : ∀ d, 0 < d → d < N → q ^ (2 * d) ≠ 1 := by
    intro d h0 h1 h
    have := Nat.le_of_dvd (by omega) (hq.dvd_of_pow_eq_one _ h)
    omega
  rcases lt_trichotomy m l with h | h | h
  · rw [if_neg (by omega)]
    have e : ∀ k, (q ^ (2 * k + 1)) ^ m * ((q ^ (2 * k + 1))⁻¹) ^ l =
        (q⁻¹ ^ (2 * k + 1)) ^ (l - m) := by
      intro k
      have hk : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hq0
      rw [inv_pow q (2 * k + 1)]
      generalize q ^ (2 * k + 1) = η at hk ⊢
      obtain ⟨t, rfl⟩ : ∃ t, l = m + t := ⟨l - m, by omega⟩
      rw [show m + t - m = t by omega, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk,
        one_pow, one_mul]
    simp_rw [e]
    apply charsum
    · rw [inv_pow, hx, inv_one]
    · rw [inv_pow]; exact inv_ne_one.2 (hne _ (by omega) (by omega))
  · subst h
    rw [if_pos rfl]
    have e : ∀ k, (q ^ (2 * k + 1)) ^ m * ((q ^ (2 * k + 1))⁻¹) ^ m = 1 := by
      intro k
      rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_pow]
    simp_rw [e]; simp
  · rw [if_neg (by omega)]
    have e : ∀ k, (q ^ (2 * k + 1)) ^ m * ((q ^ (2 * k + 1))⁻¹) ^ l =
        (q ^ (2 * k + 1)) ^ (m - l) := by
      intro k
      have hk : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hq0
      generalize q ^ (2 * k + 1) = η at hk ⊢
      obtain ⟨t, rfl⟩ : ∃ t, m = l + t := ⟨m - l, by omega⟩
      rw [show l + t - l = t by omega, pow_add, mul_comm (η ^ l), mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hk, one_pow, mul_one]
    simp_rw [e]
    exact charsum q N _ hx (hne _ (by omega) (by omega))

lemma bigsum (q z : ℂ) (N : ℕ) (hq : IsPrimitiveRoot q (2 * N)) :
    ∑ k ∈ range N, (∑ m ∈ range N, (q ^ (2 * k + 1) * z) ^ m) *
        (∑ l ∈ range N, ((q ^ (2 * k + 1))⁻¹ * z) ^ l) =
      N * ∑ m ∈ range N, z ^ (2 * m) := by
  simp_rw [sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  have : ∀ l ∈ range N, ∑ k ∈ range N, (q ^ (2 * k + 1) * z) ^ m * ((q ^ (2 * k + 1))⁻¹ * z) ^ l
      = if m = l then (N : ℂ) * z ^ (2 * m) else 0 := by
    intro l hl
    have e : ∑ k ∈ range N, (q ^ (2 * k + 1) * z) ^ m * ((q ^ (2 * k + 1))⁻¹ * z) ^ l =
        (z ^ m * z ^ l) * ∑ k ∈ range N, (q ^ (2 * k + 1)) ^ m * ((q ^ (2 * k + 1))⁻¹) ^ l := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [mul_pow, mul_pow]; ring
    rw [e, charsum2 q N m l hq (mem_range.1 hm) (mem_range.1 hl)]
    split_ifs with h
    · subst h; ring
    · simp
  rw [sum_congr rfl this, sum_ite_eq, if_pos hm]

lemma reflect (q : ℂ) (M : ℕ) (hq : q ^ (4 * M) = 1) (hq0 : q ≠ 0) (f : ℂ → ℂ)
    (hf : ∀ η, f η⁻¹ = f η) :
    ∑ k ∈ range (2 * M), f (q ^ (2 * k + 1)) = 2 * ∑ k ∈ range M, f (q ^ (2 * k + 1)) := by
  rw [two_mul M, sum_range_add, two_mul]
  congr 1
  rw [← sum_range_reflect (fun k => f (q ^ (2 * k + 1))) M]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < M := mem_range.1 hk
  rw [← hf]
  congr 1
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_add, ← hq]
  congr 1
  omega

lemma halfsum (z : ℂ) (M : ℕ) :
    ∑ m ∈ range (2 * M), z ^ (2 * m) = (1 + z ^ (2 * M)) * ∑ j ∈ range M, z ^ (2 * j) := by
  rw [two_mul M, sum_range_add, add_mul, one_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_add]; congr 1; ring

lemma core (q z : ℂ) (M : ℕ) (hM : 0 < M) (hq : IsPrimitiveRoot q (2 * (2 * M)))
    (hqN : q ^ (2 * M) = -1) (hz : z ^ (2 * M) ≠ -1) :
    (1 / (M : ℂ)) * ∑ k ∈ range M, (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z)) =
      ∑ j ∈ range M, z ^ (2 * j) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hc : (1 + z ^ (2 * M)) ≠ 0 := by
    intro h; apply hz; linear_combination h
  have hηN : ∀ k, (q ^ (2 * k + 1)) ^ (2 * M) = -1 := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul, hqN, Odd.neg_one_pow ⟨k, rfl⟩]
  have full : ∑ k ∈ range (2 * M), (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z)) =
      (2 * M : ℂ) * ∑ j ∈ range M, z ^ (2 * j) := by
    rw [sum_congr rfl fun k _ => keyfrac _ z (2 * M) (hηN k) hz, ← sum_div, bigsum q z _ hq,
      halfsum]
    field_simp
    push_cast; ring
  rw [reflect q M (by rw [show 4 * M = 2 * M * 2 by ring, pow_mul, hqN]; norm_num) hq0
    (fun η => (1 + z ^ (2 * M)) / ((1 - η * z) * (1 - η⁻¹ * z)))
    (by intro η; simp only [inv_inv]; rw [mul_comm (1 - η⁻¹ * z)])] at full
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ∑ k ∈ range M, (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z)) =
      (M : ℂ) * ∑ j ∈ range M, z ^ (2 * j) := by
    linear_combination (1 / 2 : ℂ) * full
  rw [this]; field_simp

end OMA.P13149

open OMA.P13149 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hN : (2 : ℕ) ^ (n' + 1) = 2 * 2 ^ n' := by rw [pow_succ, mul_comm]
  have hNc : (2 : ℂ) ^ (n' + 1) = ((2 * 2 ^ n' : ℕ) : ℂ) := by push_cast; ring
  have hprim : IsPrimitiveRoot (Complex.exp (Real.pi * Complex.I / 2 ^ (n' + 1)))
      (2 * (2 * 2 ^ n')) := by
    have := Complex.isPrimitiveRoot_exp (2 * (2 * 2 ^ n')) (by positivity)
    convert this using 2
    push_cast
    field_simp
    ring
  have hqN : (Complex.exp (Real.pi * Complex.I / 2 ^ (n' + 1))) ^ (2 * 2 ^ n') = -1 := by
    rw [← Complex.exp_nat_mul]
    have : ((2 * 2 ^ n' : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ (n' + 1)) = Real.pi * Complex.I := by
      rw [← hNc]; field_simp
    rw [this, Complex.exp_pi_mul_I]
  simp only [Nat.add_sub_cancel]
  rw [hN] at hz ⊢
  refine ⟨?_, ?_⟩
  · have := core _ z (2 ^ n') (by positivity) hprim hqN hz
    convert this using 2
    push_cast; ring
  · intro hz2
    have h2 : (1 : ℂ) - z ^ 2 ≠ 0 := by
      intro h; apply hz2; linear_combination -h
    rw [div_eq_iff h2]
    simp_rw [pow_mul]
    rw [mul_comm, mul_neg_geom_sum]
