import OMAStatements.S_mo_466818
import Mathlib

open OMA.S_mo_466818

theorem OMA.solution : type_of% @OMA.S_mo_466818.main := by
  intro A _ f
  have hmem : ∀ w ∈ rels, PresentedGroup.mk rels w = 1 := fun w hw => by
    change (QuotientGroup.mk w : Triangle237) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure hw
  have ha : f (PresentedGroup.of 0) ^ 2 = 1 := by
    have h0 : (PresentedGroup.of (rels := rels) 0) ^ 2 = 1 := by
      change (PresentedGroup.mk rels (FreeGroup.of 0)) ^ 2 = 1
      rw [← map_pow]
      exact hmem _ (by simp [rels])
    rw [← map_pow, h0, map_one]
  have hb : f (PresentedGroup.of 1) ^ 3 = 1 := by
    have h1 : (PresentedGroup.of (rels := rels) 1) ^ 3 = 1 := by
      change (PresentedGroup.mk rels (FreeGroup.of 1)) ^ 3 = 1
      rw [← map_pow]
      exact hmem _ (by simp [rels])
    rw [← map_pow, h1, map_one]
  have hab : (f (PresentedGroup.of 0) * f (PresentedGroup.of 1)) ^ 7 = 1 := by
    have h2 : (PresentedGroup.of (rels := rels) 0 * PresentedGroup.of (rels := rels) 1) ^ 7 = 1 := by
      change (PresentedGroup.mk rels (FreeGroup.of 0) * PresentedGroup.mk rels (FreeGroup.of 1)) ^ 7 = 1
      rw [← map_mul, ← map_pow]
      exact hmem _ (by simp [rels])
    rw [← map_mul, ← map_pow, h2, map_one]
  set x := f (PresentedGroup.of 0)
  set y := f (PresentedGroup.of 1)
  have hxy : x * y = 1 := by
    have h7 : (x * y) ^ 7 = x * y := by
      calc (x * y) ^ 7 = x ^ 7 * y ^ 7 := mul_pow x y 7
      _ = (x ^ 2) ^ 3 * x * ((y ^ 3) ^ 2 * y) := by group
      _ = 1 ^ 3 * x * (1 ^ 2 * y) := by rw [ha, hb]
      _ = x * y := by group
    rw [hab] at h7
    exact h7.symm
  have hx_eq : x = y⁻¹ := eq_inv_of_mul_eq_one_left hxy
  have hy2 : y ^ 2 = 1 := by
    have h : (y⁻¹) ^ 2 = 1 := by simpa [hx_eq] using ha
    simpa [inv_pow] using h
  have hy1 : y = 1 := by
    calc y = y ^ 3 * (y ^ 2)⁻¹ := by group
    _ = 1 * 1⁻¹ := by rw [hb, hy2]
    _ = 1 := by group
  have hx1 : x = 1 := by rw [hx_eq, hy1, inv_one]
  ext g
  fin_cases g
  · simpa using hx1
  · simpa using hy1
