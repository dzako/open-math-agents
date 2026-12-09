import OMAStatements.S_mo_235697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨?_, ?_, fun c r h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · rw [abs_le] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
  · norm_num
