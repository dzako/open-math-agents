import OMAStatements.S_mo_282000
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact ⟨0, 1, c, d, by simp [ha], by simp [hb], by ring, by ring⟩
      · have hc : c = 0 := by
          have : b * c = 0 := by rw [← h, ha, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hb
        exact ⟨1, d / b, 0, b, by simp [ha], by ring, by simp [hc], (div_mul_cancel₀ d hb).symm⟩
    · refine ⟨1, c / a, a, b, by ring, by ring, (div_mul_cancel₀ c ha).symm, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
