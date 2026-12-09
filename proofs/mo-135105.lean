import OMAStatements.S_mo_135105

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105.main) := by
  intro hmain
  have h1 : IsCoprime (1 : ℂ[X]) 1 := ⟨1, 0, by simp⟩
  have h01 : IsCoprime (0 : ℂ[X]) 1 := ⟨0, 1, by simp⟩
  have heq : (0 : ℂ[X]) * 1 ^ 2 = (derivative 1 * 1 - 1 * derivative 1) * 1 := by simp
  have hdeg0 : (0 : ℂ[X]).natDegree = 0 := Polynomial.natDegree_zero
  let z : Fin ((0 : ℂ[X]).natDegree + 1) → ℂ := fun _ => 0
  have hz_inj : Function.Injective z := by
    intro i j _
    ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hz_eval : ∀ i, (1 : ℂ[X]).eval (z i) ≠ 0 := fun _ => by simp
  obtain ⟨δ, hδpos, hδ⟩ := hmain 1 1 0 1 h1 one_ne_zero h01 one_ne_zero heq z hz_inj hz_eval 1 zero_lt_one
  let a : Fin ((0 : ℂ[X]).natDegree + 1) → ℂ := fun _ => ((δ / 2 : ℝ) : ℂ)
  have hsum : ∑ i : Fin ((0 : ℂ[X]).natDegree + 1),
      ‖a i - (derivative (1 : ℂ[X]) * 1 - 1 * derivative (1 : ℂ[X])).eval (z i) /
        ((1 : ℂ[X]).eval (z i)) ^ 2‖ < δ := by
    have hcard : Fintype.card (Fin ((0 : ℂ[X]).natDegree + 1)) = 1 := by
      simp [hdeg0]
    have hpt : ∀ i : Fin ((0 : ℂ[X]).natDegree + 1),
        ‖a i - (derivative (1 : ℂ[X]) * 1 - 1 * derivative (1 : ℂ[X])).eval (z i) /
          ((1 : ℂ[X]).eval (z i)) ^ 2‖ = δ / 2 := by
      intro i
      have h0 : (derivative (1 : ℂ[X]) * 1 - 1 * derivative (1 : ℂ[X])).eval (z i) /
          ((1 : ℂ[X]).eval (z i)) ^ 2 = 0 := by simp
      rw [h0, sub_zero]
      simp [a, abs_of_pos hδpos]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, hcard, one_smul]
    linarith
  obtain ⟨P₁, Q₁, _, hdegP, hdegQ, _, _, hval⟩ := hδ a hsum
  have hP0 : P₁.natDegree = 0 := by simpa using hdegP
  have hQ0 : Q₁.natDegree = 0 := by simpa using hdegQ
  have hdP : derivative P₁ = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.derivative_C]
  have hdQ : derivative Q₁ = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.derivative_C]
  have hi0 := (hval ⟨0, by omega⟩).2
  rw [hdP, hdQ] at hi0
  simp only [a, zero_mul, mul_zero, sub_self, Polynomial.eval_zero, zero_div] at hi0
  have hre := congrArg Complex.re hi0
  simp at hre
  linarith
