import OMAStatements.S_arxiv_2402_00158
import Mathlib

open MvPolynomial OMA.S_arxiv_2402_00158

theorem OMA.half2 : (C (1/2:ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
  rw [← map_ofNat C 2, ← C_mul]; norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have g1 : φ₃ ^ 2 ∈ Ieven (m+2) := Ideal.subset_span (by simp)
    have g2 : φ₂ (m+2) ^ 2 ∈ Ieven (m+2) := Ideal.subset_span (by simp)
    have g3 : φ₁ (m+2) * φ₂ (m+2) * φ₃ ∈ Ieven (m+2) := Ideal.subset_span (by simp)
    constructor
    · have e : y ^ (2 * (m+2) + 2) = y^2 * φ₂ (m+2) ^ 2 - (x^(2*m+2) - 2 * x^m * y^(m+2)) * φ₃ ^ 2 := by
        simp only [φ₁, φ₂, φ₃]; ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ g2) (Ideal.mul_mem_left _ _ g1)
    · have e : x * y ^ (2 * (m+2) + 1) = C (1/2:ℂ) * (x*y * φ₂ (m+2) ^ 2 - φ₁ (m+2) * φ₂ (m+2) * φ₃
          + 2 * x^(m+1) * y^(m+1) * φ₃ ^ 2) := by
        simp only [φ₁, φ₂, φ₃]
        linear_combination (-(x * y ^ (2 * (m+2) + 1))) * OMA.half2
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ g2) g3)
        (Ideal.mul_mem_left _ _ g1))
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have g1 : φ₃ ^ 2 ∈ Iodd (m+1) := Ideal.subset_span (by simp)
    have g2 : φ₁ (m+1) * φ₂ (m+1) ∈ Iodd (m+1) := Ideal.subset_span (by simp)
    have g3 : φ₂ (m+1) ^ 2 * φ₃ ∈ Iodd (m+1) := Ideal.subset_span (by simp)
    constructor
    · have e : y ^ (2 * (m+1) + 2) = x^(2*m) * φ₃ ^ 2 - y^2 * (φ₁ (m+1) * φ₂ (m+1)) := by
        simp only [φ₁, φ₂, φ₃]; ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ g1) (Ideal.mul_mem_left _ _ g2)
    · have e : x * y ^ (2 * (m+1) + 1) = C (1/2:ℂ) * (φ₂ (m+1) ^ 2 * φ₃
          + 2 * x^m * y^m * φ₃ ^ 2 - x * y * (φ₁ (m+1) * φ₂ (m+1))) := by
        simp only [φ₁, φ₂, φ₃]
        linear_combination (-(x * y ^ (2 * (m+1) + 1))) * OMA.half2
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.add_mem _ g3 (Ideal.mul_mem_left _ _ g1))
        (Ideal.mul_mem_left _ _ g2))
  · have hS : standardMonomials n = ↑((({0} : Finset ℕ) ×ˢ Finset.range (2*n+2)) ∪
        (({1} : Finset ℕ) ×ˢ Finset.range (2*n+1)) ∪ (Finset.Ico 2 (2*n) ×ˢ Finset.range 2)) := by
      ext ⟨a, b⟩
      simp only [standardMonomials, Set.mem_setOf_eq, Finset.coe_union, Finset.coe_product,
        Set.mem_union, Set.mem_prod, Finset.coe_singleton, Set.mem_singleton_iff,
        Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico]
      omega
    rw [hS, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, Nat.card_Ico]
      omega
    · rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2; simp at h1 h2; omega
    · rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2; simp at h1 h2; omega
