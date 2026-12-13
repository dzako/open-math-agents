import OMAReductions.R_oeis_a121082_R2
import Mathlib

-- The reflection approach follows @JohannesDav on A121087.R1.H1.

theorem OMA.solution : OMA.R_oeis_a121082_R2.H1 := by
  intro a b c H
  apply H (fun x y z => x^2 + y^2 + 1 = z^2 ∧ 0 < z)
  · norm_num
  rintro x y z ⟨eq,hz⟩
  refine ⟨⟨by linarith,hz⟩,⟨by linarith,hz⟩,by linarith,?_⟩
  by_contra! h
  have cmp : (3*z)^2 ≤ (2*(x+y))^2 := sq_le_sq' (by omega) (by omega)
  nlinarith [sq_nonneg (x-y)]
