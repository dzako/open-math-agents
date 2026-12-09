import OMAStatements.S_oeis_a141387
import Mathlib.Tactic

open OMA.S_oeis_a141387
open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := by
  intro n k
  constructor
  ·
    simp only [J₁, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, raising, triangle]
    let A : ℕ → ℂ := fun i => if k.val = i + 1 then ((Real.sqrt (((n - i) * (i + 1) : ℕ) : ℝ)) : ℂ) else 0
    let B : ℕ → ℂ := fun i => if i = k.val + 1 then ((Real.sqrt (((n - k.val) * (k.val + 1) : ℕ) : ℝ)) : ℂ) else 0
    let F : ℕ → ℂ := fun i => ((1/2 : ℂ) • (A i + B i)) * ((1/2 : ℂ) • (B i + A i))
    change (∑ j : Fin (n+1), F j) = ((n + 2 * k.val * (n - k.val) : ℕ) : ℂ) / 4
    rw [Fin.sum_univ_eq_sum_range F (n+1)]
    have hAB : ∀ i, A i * B i = 0 := by
      intro i
      by_cases h1 : k.val = i + 1
      · have hB0 : B i = 0 := by
          simp only [B]
          rw [if_neg]
          omega
        rw [hB0, mul_zero]
      · have hA0 : A i = 0 := by simp [A, h1]
        rw [hA0, zero_mul]
    have hF : ∀ i, F i = (1/4 : ℂ) * (A i)^2 + (1/4 : ℂ) * (B i)^2 := by
      intro i
      have h := hAB i
      simp only [F, smul_eq_mul]
      ring_nf
      rw [h]
      ring
    simp only [hF]
    rw [Finset.sum_add_distrib]
    have hA : (∑ x ∈ range (n+1), (1/4 : ℂ) * (A x)^2) = (1/4 : ℂ) * (∑ x ∈ range (n+1), (A x)^2) := by
      rw [Finset.mul_sum]
    have hB : (∑ x ∈ range (n+1), (1/4 : ℂ) * (B x)^2) = (1/4 : ℂ) * (∑ x ∈ range (n+1), (B x)^2) := by
      rw [Finset.mul_sum]
    rw [hA, hB]
    have hsq : ∀ u : ℝ, 0 ≤ u → ((Real.sqrt u : ℂ))^2 = (u : ℂ) := by
      intro u hu
      rw [← Complex.ofReal_pow, Real.sq_sqrt hu]
    have hA2 : ∀ x : ℕ, (A x)^2 = if k.val = x + 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0 := by
      intro x
      by_cases h : k.val = x + 1
      · simp only [A, h, if_true]
        exact hsq _ (by positivity)
      · simp [A, h]
    have hB2 : ∀ x : ℕ, (B x)^2 = if x = k.val + 1 then (((n - k.val) * (k.val + 1) : ℕ) : ℂ) else 0 := by
      intro x
      by_cases h : x = k.val + 1
      · simp only [B, h, if_true]
        exact hsq _ (by positivity)
      · simp [B, h]
    simp only [hA2, hB2]
    have hSB : (∑ x ∈ range (n+1), (if x = k.val + 1 then (((n - k.val) * (k.val + 1) : ℕ) : ℂ) else 0))
        = if k.val = n then 0 else (((n - k.val) * (k.val + 1) : ℕ) : ℂ) := by
      rw [Finset.sum_ite_eq']
      by_cases h : k.val = n
      · have hmem : ¬ (k.val + 1 ∈ Finset.range (n + 1)) := by
          simp only [Finset.mem_range]; omega
        rw [if_neg hmem, if_pos h]
      · have hmem : k.val + 1 ∈ Finset.range (n + 1) := by
          simp only [Finset.mem_range]; omega
        rw [if_pos hmem, if_neg h]
    have hSA : (∑ x ∈ range (n+1), (if k.val = x + 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0))
        = if k.val = 0 then 0 else (((n - (k.val - 1)) * ((k.val - 1) + 1) : ℕ) : ℂ) := by
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0]
        apply Finset.sum_eq_zero
        intro x hx
        rw [if_neg]
        omega
      · rw [if_neg hk0]
        have hcongr : (∑ x ∈ range (n+1), (if k.val = x + 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0))
            = ∑ x ∈ range (n+1), (if x = k.val - 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : k.val = x + 1
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        rw [hcongr, Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_range.mpr (by omega : k.val - 1 < n + 1))]
    rw [hSA, hSB]
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · rw [if_pos hk0]
      rcases eq_or_ne k.val n with hkn | hkn
      · rw [if_pos hkn]
        have hn0 : n = 0 := by omega
        subst hn0
        simp
      · rw [if_neg hkn]
        have hnk : n - k.val = n := by omega
        rw [hnk]
        simp [hk0]
        ring
    · rw [if_neg hk0]
      rcases eq_or_ne k.val n with hkn | hkn
      · rw [if_pos hkn]
        have h1 : n - (k.val - 1) = 1 := by omega
        have h2 : (k.val - 1) + 1 = n := by omega
        have hnk : n - k.val = 0 := by omega
        rw [h1, h2, hnk]
        simp only [mul_zero, Nat.cast_zero, mul_one, zero_add, Nat.cast_ofNat]
        ring_nf
      · rw [if_neg hkn]
        have h1 : n - (k.val - 1) = n + 1 - k.val := by omega
        have h2 : (k.val - 1) + 1 = k.val := by omega
        rw [h1, h2]
        push_cast [Nat.cast_sub (by omega : k.val ≤ n + 1), Nat.cast_sub (by omega : k.val ≤ n)]
        field_simp
        ring

  ·
    simp only [J₂, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, raising, triangle]
    let A : ℕ → ℂ := fun i => if k.val = i + 1 then ((Real.sqrt (((n - i) * (i + 1) : ℕ) : ℝ)) : ℂ) else 0
    let B : ℕ → ℂ := fun i => if i = k.val + 1 then ((Real.sqrt (((n - k.val) * (k.val + 1) : ℕ) : ℝ)) : ℂ) else 0
    let F : ℕ → ℂ := fun i => ((-Complex.I/2 : ℂ) • (A i - B i)) * ((-Complex.I/2 : ℂ) • (B i - A i))
    change (∑ j : Fin (n+1), F j) = ((n + 2 * k.val * (n - k.val) : ℕ) : ℂ) / 4
    rw [Fin.sum_univ_eq_sum_range F (n+1)]
    have hAB : ∀ i, A i * B i = 0 := by
      intro i
      by_cases h1 : k.val = i + 1
      · have hB0 : B i = 0 := by
          simp only [B]
          rw [if_neg]
          omega
        rw [hB0, mul_zero]
      · have hA0 : A i = 0 := by simp [A, h1]
        rw [hA0, zero_mul]
    have hF : ∀ i, F i = (1/4 : ℂ) * (A i)^2 + (1/4 : ℂ) * (B i)^2 := by
      intro i
      have h := hAB i
      simp only [F, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      have h2 : (-1 : ℂ) * A i * B i * (1/2) = 0 := by
        linear_combination (-(1/2) : ℂ) * h
      rw [h2]
      ring
    simp only [hF]
    rw [Finset.sum_add_distrib]
    have hA : (∑ x ∈ range (n+1), (1/4 : ℂ) * (A x)^2) = (1/4 : ℂ) * (∑ x ∈ range (n+1), (A x)^2) := by
      rw [Finset.mul_sum]
    have hB : (∑ x ∈ range (n+1), (1/4 : ℂ) * (B x)^2) = (1/4 : ℂ) * (∑ x ∈ range (n+1), (B x)^2) := by
      rw [Finset.mul_sum]
    rw [hA, hB]
    have hsq : ∀ u : ℝ, 0 ≤ u → ((Real.sqrt u : ℂ))^2 = (u : ℂ) := by
      intro u hu
      rw [← Complex.ofReal_pow, Real.sq_sqrt hu]
    have hA2 : ∀ x : ℕ, (A x)^2 = if k.val = x + 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0 := by
      intro x
      by_cases h : k.val = x + 1
      · simp only [A, h, if_true]
        exact hsq _ (by positivity)
      · simp [A, h]
    have hB2 : ∀ x : ℕ, (B x)^2 = if x = k.val + 1 then (((n - k.val) * (k.val + 1) : ℕ) : ℂ) else 0 := by
      intro x
      by_cases h : x = k.val + 1
      · simp only [B, h, if_true]
        exact hsq _ (by positivity)
      · simp [B, h]
    simp only [hA2, hB2]
    have hSB : (∑ x ∈ range (n+1), (if x = k.val + 1 then (((n - k.val) * (k.val + 1) : ℕ) : ℂ) else 0))
        = if k.val = n then 0 else (((n - k.val) * (k.val + 1) : ℕ) : ℂ) := by
      rw [Finset.sum_ite_eq']
      by_cases h : k.val = n
      · have hmem : ¬ (k.val + 1 ∈ Finset.range (n + 1)) := by
          simp only [Finset.mem_range]; omega
        rw [if_neg hmem, if_pos h]
      · have hmem : k.val + 1 ∈ Finset.range (n + 1) := by
          simp only [Finset.mem_range]; omega
        rw [if_pos hmem, if_neg h]
    have hSA : (∑ x ∈ range (n+1), (if k.val = x + 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0))
        = if k.val = 0 then 0 else (((n - (k.val - 1)) * ((k.val - 1) + 1) : ℕ) : ℂ) := by
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0]
        apply Finset.sum_eq_zero
        intro x hx
        rw [if_neg]
        omega
      · rw [if_neg hk0]
        have hcongr : (∑ x ∈ range (n+1), (if k.val = x + 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0))
            = ∑ x ∈ range (n+1), (if x = k.val - 1 then (((n - x) * (x + 1) : ℕ) : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : k.val = x + 1
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        rw [hcongr, Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_range.mpr (by omega : k.val - 1 < n + 1))]
    rw [hSA, hSB]
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · rw [if_pos hk0]
      rcases eq_or_ne k.val n with hkn | hkn
      · rw [if_pos hkn]
        have hn0 : n = 0 := by omega
        subst hn0
        simp
      · rw [if_neg hkn]
        have hnk : n - k.val = n := by omega
        rw [hnk]
        simp [hk0]
        ring
    · rw [if_neg hk0]
      rcases eq_or_ne k.val n with hkn | hkn
      · rw [if_pos hkn]
        have h1 : n - (k.val - 1) = 1 := by omega
        have h2 : (k.val - 1) + 1 = n := by omega
        have hnk : n - k.val = 0 := by omega
        rw [h1, h2, hnk]
        simp only [mul_zero, Nat.cast_zero, mul_one, zero_add, Nat.cast_ofNat]
        ring_nf
      · rw [if_neg hkn]
        have h1 : n - (k.val - 1) = n + 1 - k.val := by omega
        have h2 : (k.val - 1) + 1 = k.val := by omega
        rw [h1, h2]
        push_cast [Nat.cast_sub (by omega : k.val ≤ n + 1), Nat.cast_sub (by omega : k.val ≤ n)]
        field_simp
        ring

