import OMAReductions.R_mo_248014_R1

open MeasureTheory Filter Finset OMA.S_mo_248014

theorem OMA.solution : OMA.R_mo_248014_R1.H1 := by
  classical
  intro d n f b hb nn bd
  let S := univ.filter (fun x => f x ≤ 2 * b ^ n)
  have ex (x : Fin d → Bool) (hx : x ∈ Sᶜ) : 2 * b ^ n ≤ f x := by
    have := mem_compl.mp hx
    exact le_of_not_ge (fun h => this (mem_filter.mpr ⟨mem_univ _,h⟩))
  have ineq : (Sᶜ.card : ℝ) * (2 * b ^ n) ≤ (Fintype.card (Fin d → Bool) : ℝ) * b ^ n := by
    calc
      _ = ∑ _x ∈ Sᶜ, 2 * b ^ n := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ Sᶜ, f x := sum_le_sum ex
      _ ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg fun x => nn x
      _ ≤ _ := bd
  rw [← mul_assoc] at ineq
  have count := le_of_mul_le_mul_right ineq (pow_pos hb _)
  have all : (Sᶜ.card : ℝ) + S.card = Fintype.card (Fin d → Bool) := by
    exact_mod_cast card_compl_add_card S
  change 1 / 2 ≤ (S.card : ℝ) / Fintype.card (Fin d → Bool)
  rw [le_div_iff₀ (by positivity : 0 < (Fintype.card (Fin d → Bool) : ℝ))]
  linarith
