import OMAStatements.S_mo_424653
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_424653.main := by
  intro K _ n m hn hm ζ η s t hζ hη
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hζ; exact zero_ne_one hζ
  have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hη; exact zero_ne_one hη
  refine ⟨by rw [mul_pow, mul_pow, hζ, hη, one_mul, one_mul], by rw [← mul_assoc, inv_mul_cancel₀ hζ0, one_mul],
    by rw [← mul_assoc, inv_mul_cancel₀ hη0, one_mul]⟩
