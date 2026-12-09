import OMAStatements.S_mo_505910
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Credit: @nithinlw
-- Proves OMA.S_mo_505910.main: Jacobian ideal example in C[[x, y]].

namespace OMA.Proof_mo_505910

open OMA.S_mo_505910

private lemma pderiv_0_x : MvPowerSeries.pderiv ℂ 0 x = 1 := by
  simp [x]

private lemma pderiv_1_x : MvPowerSeries.pderiv ℂ 1 x = 0 := by
  simp [x]

private lemma pderiv_0_y : MvPowerSeries.pderiv ℂ 0 y = 0 := by
  simp [y]

private lemma pderiv_1_y : MvPowerSeries.pderiv ℂ 1 y = 1 := by
  simp [y]

private lemma pderiv_0_x2 : MvPowerSeries.pderiv ℂ 0 (x ^ 2) = 2 * x := by
  rw [sq, (MvPowerSeries.pderiv ℂ 0).leibniz, pderiv_0_x, smul_eq_mul]; ring

private lemma pderiv_1_x2 : MvPowerSeries.pderiv ℂ 1 (x ^ 2) = 0 := by
  rw [sq, (MvPowerSeries.pderiv ℂ 1).leibniz, pderiv_1_x, smul_eq_mul]; ring

private lemma pderiv_0_y2 : MvPowerSeries.pderiv ℂ 0 (y ^ 2) = 0 := by
  rw [sq, (MvPowerSeries.pderiv ℂ 0).leibniz, pderiv_0_y, smul_eq_mul]; ring

private lemma pderiv_1_y2 : MvPowerSeries.pderiv ℂ 1 (y ^ 2) = 2 * y := by
  rw [sq, (MvPowerSeries.pderiv ℂ 1).leibniz, pderiv_1_y, smul_eq_mul]; ring

private lemma pderiv_0_xy2 : MvPowerSeries.pderiv ℂ 0 (x * y ^ 2) = y ^ 2 := by
  rw [(MvPowerSeries.pderiv ℂ 0).leibniz, pderiv_0_x, pderiv_0_y2, smul_eq_mul, smul_eq_mul]; ring

private lemma pderiv_1_xy2 : MvPowerSeries.pderiv ℂ 1 (x * y ^ 2) = 2 * x * y := by
  rw [(MvPowerSeries.pderiv ℂ 1).leibniz, pderiv_1_x, pderiv_1_y2, smul_eq_mul, smul_eq_mul]; ring

private lemma minor_x2_y2 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  dsimp only [minor]
  rw [pderiv_0_x2, pderiv_1_x2, pderiv_0_y2, pderiv_1_y2]; ring

private lemma minor_x2_xy2 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  dsimp only [minor]
  rw [pderiv_0_x2, pderiv_1_x2, pderiv_0_xy2, pderiv_1_xy2]; ring

private lemma minor_y2_xy2 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  dsimp only [minor]
  rw [pderiv_0_y2, pderiv_1_y2, pderiv_0_xy2, pderiv_1_xy2]; ring

private lemma jac_two : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  dsimp only [Jac]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [minor_x2_y2]
  · rintro rfl
    exact ⟨0, 1, by decide, minor_x2_y2.symm⟩

private lemma jac_three :
    Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  dsimp only [Jac]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [minor_x2_y2, minor_x2_xy2, minor_y2_xy2]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, minor_x2_y2.symm⟩
    · exact ⟨0, 2, by decide, minor_x2_xy2.symm⟩
    · exact ⟨1, 2, by decide, minor_y2_xy2.symm⟩

private lemma coeff_mul_x_eq_zero (f : R) (d : Fin 2 →₀ ℕ) (hd : d 0 = 0) :
    MvPowerSeries.coeff d (x * f) = 0 := by
  rw [x, MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  have hp0 : p.1 0 = 0 := by
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hp
    simp only [Finsupp.coe_add, Pi.add_apply, hd] at h0
    omega
  have hne : p.1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h
    have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
    simp [hp0] at this
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial, if_neg hne, zero_mul]

private lemma neg_two_y3_not_mem : (-2 * y ^ 3 : R) ∉ Ideal.span {4 * x * y} := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨g, hg⟩
  have h1 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (-2 * y ^ 3 : R) =
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (x * (4 * y * g)) := by
    have : (4 * x * y) * g = x * (4 * y * g) := by ring
    rw [← this, ← hg]
  have hrhs : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (x * (4 * y * g)) = 0 :=
    coeff_mul_x_eq_zero _ _ (by simp)
  have hlhs : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (-2 * y ^ 3 : R) = -2 := by
    have hy3 : (y ^ 3 : R) = MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 3) (1 : ℂ) := by
      rw [y, MvPowerSeries.X_pow_eq]
    have hmul : (-2 * y ^ 3 : R) = (-2 : ℂ) • (y ^ 3 : R) := by
      rw [neg_mul, neg_smul, show (2 : ℂ) • (y ^ 3 : R) = 2 * y ^ 3 by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, two_mul]]
    rw [hmul, map_smul, hy3, MvPowerSeries.coeff_monomial_same]
    norm_num
  rw [hlhs, hrhs] at h1
  norm_num at h1

end OMA.Proof_mo_505910

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, OMA.Proof_mo_505910.jac_two, OMA.Proof_mo_505910.jac_three, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [OMA.Proof_mo_505910.jac_two, OMA.Proof_mo_505910.jac_three]
    refine lt_of_le_of_ne ?_ ?_
    · apply Ideal.span_mono
      intro p hp
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hp ⊢
      exact Or.inl hp
    · intro heq
      have hmem : (-2 * OMA.S_mo_505910.y ^ 3 : OMA.S_mo_505910.R) ∈
          Ideal.span {4 * OMA.S_mo_505910.x * OMA.S_mo_505910.y} := by
        rw [heq]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact OMA.Proof_mo_505910.neg_two_y3_not_mem hmem
