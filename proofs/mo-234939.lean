import OMAStatements.S_mo_234939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(N.factorial : ℤ), by exact_mod_cast (Nat.factorial_pos N).ne', ?_⟩
  intro H hH hm
  by_contra hle
  push_neg at hle
  apply hm
  have h0 : H.index ≠ 0 := hH.index_ne_zero
  have hmem : (H.index : ℤ) ∈ H := by simpa using AddSubgroup.nsmul_index_mem H (1 : ℤ)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h0) hle
  rw [hc]
  push_cast
  have := H.zsmul_mem hmem (c : ℤ)
  simpa [mul_comm] using this
