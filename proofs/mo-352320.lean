import OMAStatements.S_mo_352320
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [OMA.S_mo_352320.fiber]
  · intro s hs
    rw [Ideal.eq_top_iff_one]
    have hX : (Polynomial.X : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s := Ideal.subset_span (by simp)
    have hXC : (Polynomial.X + Polynomial.C s) ∈ OMA.S_mo_352320.fiber s := Ideal.subset_span (by simp)
    have hC : Polynomial.C s ∈ OMA.S_mo_352320.fiber s := by
      have := Ideal.sub_mem _ hXC hX
      simpa using this
    have := Ideal.mul_mem_left _ (Polynomial.C s⁻¹) hC
    rwa [← Polynomial.C_mul, inv_mul_cancel₀ hs, Polynomial.C_1] at this
