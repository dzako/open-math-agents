import OMAStatements.S_mo_360029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ ψ
  classical
  have hJ : (∑ a : F, χ a * χ (1 - a)) = jacobiSum χ χ := rfl
  rw [hJ]
  split_ifs with h
  · have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right h
    have h1 := jacobiSum_nontrivial_inv hχ
    rw [hinv] at h1
    rw [h1]
    have hsq : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      rcases hp.eq_two_or_odd' with h2 | hodd
      · subst h2; norm_num
      · obtain ⟨k, rfl⟩ := hodd
        intro hc
        have : (2*k+1)^2 % 4 = 1 := by
          have : (2*k+1)^2 = 4*(k*k+k) + 1 := by ring
          omega
        omega
    obtain ⟨s, hs⟩ := hsq
    have hs0 : s ≠ 0 := by
      rintro rfl; simp at hs
    have hu : IsUnit s := Ne.isUnit hs0
    have : χ (-1) = 1 := by
      rw [hs, map_mul]
      have := congrArg (fun φ : MulChar F ℂ => φ s) h
      simp only [MulChar.coeToFun_mul, Pi.mul_apply] at this
      rw [this, MulChar.one_apply hu]
    rw [this]
  · have hc : (Fintype.card F : ℂ) ≠ 0 := by
      rw [hcard]; exact_mod_cast pow_ne_zero 2 hp.ne_zero
    rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hc h
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F), sq]
