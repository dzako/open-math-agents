import OMAStatements.S_mo_201370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201370.main := by
  intro n a b c
  first
    | exact EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter
    | exact EuclideanGeometry.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter
