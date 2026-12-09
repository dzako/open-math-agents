import OMAStatements.S_mo_214586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214586.main := by
  intro a z hD hz
  set K : ℚ := 36 * (a^3 - 3*a^2 + 3) * (a^3 - 6*a^2 + 12*a - 6) * (a^9 - 18*a^8 + 144*a^7 - 666*a^6 + 1836*a^5 - 3024*a^4 + 3348*a^3 - 2592*a^2 + 1296*a - 216) with hK
  have h : OMA.S_mo_214586.Q (OMA.S_mo_214586.N a / OMA.S_mo_214586.D a) = OMA.S_mo_214586.Q a * (K / (OMA.S_mo_214586.D a)^2)^2 := by
    unfold OMA.S_mo_214586.Q OMA.S_mo_214586.N
    field_simp
    unfold OMA.S_mo_214586.D
    rw [hK]
    ring
  exact ⟨z * (K / (OMA.S_mo_214586.D a)^2), by rw [h, ← hz]; ring⟩
