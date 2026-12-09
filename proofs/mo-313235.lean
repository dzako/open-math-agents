import OMAStatements.S_mo_313235
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L h1 h2
  have hL : 0 < L := by linarith [Real.pi_pos]
  refine ⟨?_, fun n hn => ?_⟩
  · have h3 : Real.pi / L < 1 := by rw [div_lt_one hL]; exact h1
    have h4 : 0 < Real.pi / L := div_pos Real.pi_pos hL
    nlinarith
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h5 : 1 ≤ (n : ℝ) * Real.pi / L := by
      rw [le_div_iff₀ hL]
      nlinarith [Real.pi_pos]
    nlinarith
