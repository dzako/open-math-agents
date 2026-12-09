import OMAStatements.S_mo_229254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  constructor
  · intro a1 a2 a3 a4 p q r h
    have h1 := h 1
    have hm1 := h (-1)
    have h2 := h 2
    have hm2 := h (-2)
    have e4 : -(a1 + 5) = r + p := by
      linear_combination ((h2 + hm2) - 4 * (h1 + hm1)) / 24
    have e3 : a2 + 10 = 1 + p * r + q := by
      linear_combination ((h2 - hm2) - 2 * (h1 - hm1)) / 12
    have e2 : -(a3 + 10) = p + q * r - 1 := by
      linear_combination (h1 + hm1) / 2 - e4
    have e1 : a4 + 5 = q - r := by
      linear_combination (h1 - hm1) / 2 - e3
    have ha1 : a1 = -(r + p) - 5 := by linear_combination -e4
    have ha2 : a2 = 1 + p * r + q - 10 := by linear_combination e3
    have ha3 : a3 = -(p + q * r - 1) - 10 := by linear_combination -e2
    have ha4 : a4 = q - r - 5 := by linear_combination e1
    rw [ha1, ha2, ha3, ha4]
    unfold OMA.S_mo_229254.P5
    ring
  · intro a1 a2 a3 a4 a5 p q r s h
    have h1 := h 1
    have hm1 := h (-1)
    have h2 := h 2
    have hm2 := h (-2)
    have h3 := h 3
    have hm3 := h (-3)
    have e5 : -(a1 + 6) = p + r := by
      linear_combination ((h3 - hm3) - 4 * (h2 - hm2) + 5 * (h1 - hm1)) / 240
    have e3 : -(a3 + 20) = p * s + q * r - 2 := by
      linear_combination ((h2 - hm2) - 2 * (h1 - hm1)) / 12 - 5 * e5
    have e1 : -(a5 + 6) = -q - s := by
      linear_combination (h1 - hm1) / 2 - e5 - e3
    have e4 : a2 + 15 = s + p * r + q := by
      linear_combination ((h2 + hm2) - 4 * (h1 + hm1)) / 24
    have e2 : a4 + 15 = q * s - p - r := by
      linear_combination (h1 + hm1) / 2 - e4
    have ha1 : a1 = -(p + r) - 6 := by linear_combination -e5
    have ha2 : a2 = s + p * r + q - 15 := by linear_combination e4
    have ha3 : a3 = -(p * s + q * r - 2) - 20 := by linear_combination -e3
    have ha4 : a4 = q * s - p - r - 15 := by linear_combination e2
    have ha5 : a5 = q + s - 6 := by linear_combination -e1
    rw [ha1, ha2, ha3, ha4, ha5]
    unfold OMA.S_mo_229254.P6
    ring
