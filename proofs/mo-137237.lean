import OMAStatements.S_mo_137237
import Mathlib

open OMA.S_mo_137237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137237.main) := by
  intro h
  have hs := h 3 (by norm_num)
  have hq : expAtOrigin (3, 4) ∈ expAtOrigin '' {v : ℝ × ℝ | v.1 = 3} := ⟨(3, 4), rfl, rfl⟩
  rw [hs] at hq
  obtain ⟨_, _, hd⟩ := hq
  have h5 : Real.sqrt ((3:ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3:ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h6 : Real.sqrt ((2 * 3 : ℝ) ^ 2 + 0 ^ 2) = 6 := by
    rw [show (2 * 3 : ℝ) ^ 2 + 0 ^ 2 = 6 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [expAtOrigin, hyperbolicDist, h5, h6] at hd
  have e1 : (1 : ℝ) * Real.cosh 5 - 0 * (Real.sinh 5 / 5 * 3) - 0 * (Real.sinh 5 / 5 * 4)
      = Real.cosh 5 := by ring
  have e2 : Real.cosh 6 * Real.cosh 5 - Real.sinh 6 / 6 * (2 * 3) * (Real.sinh 5 / 5 * 3)
      - Real.sinh 6 / 6 * 0 * (Real.sinh 5 / 5 * 4)
      = Real.cosh 6 * Real.cosh 5 - 3 / 5 * (Real.sinh 6 * Real.sinh 5) := by ring
  rw [e1, e2] at hd
  have c5 : 1 ≤ Real.cosh 5 := Real.one_le_cosh 5
  have s5 : 0 < Real.sinh 5 := Real.sinh_pos_iff.mpr (by norm_num)
  have s6 : 0 < Real.sinh 6 := Real.sinh_pos_iff.mpr (by norm_num)
  have l5 : Real.sinh 5 < Real.cosh 5 := Real.sinh_lt_cosh 5
  have l6 : Real.sinh 6 < Real.cosh 6 := Real.sinh_lt_cosh 6
  have c6 : 5 / 2 < Real.cosh 6 := by
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp (6 : ℝ)
    have := Real.exp_pos (-6 : ℝ)
    linarith
  have hp : Real.sinh 6 * Real.sinh 5 ≤ Real.cosh 6 * Real.cosh 5 :=
    mul_le_mul l6.le l5.le s5.le (by linarith)
  have hy : Real.cosh 5 < Real.cosh 6 * Real.cosh 5 - 3 / 5 * (Real.sinh 6 * Real.sinh 5) := by
    nlinarith
  have := Real.arcosh_injOn (Set.mem_Ici.mpr c5) (Set.mem_Ici.mpr (by linarith)) hd
  linarith
