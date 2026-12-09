import OMAStatements.S_mo_321551
import Mathlib

-- Problem: The word modular in the notion ``modular lattice''
-- Upstream: formal-conjectures statements/mo-321551.lean:0 (declaration OMA.S_mo_321551.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hmod x y z hxz
  have h1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [inf_comm y z, ← inf_assoc, inf_eq_left.mpr hxz]
  have h2 : (x ⊔ y) ⊔ z = y ⊔ z := by
    rw [sup_comm x y, sup_assoc, sup_eq_right.mpr hxz]
  have e1 := hmod x (y ⊓ z)
  have e2 := hmod (x ⊔ y) z
  have e3 := hmod x y
  have e4 := hmod y z
  rw [h1] at e1
  rw [h2] at e2
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  have heq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  by_contra hne
  exact (hρ (lt_of_le_of_ne hle hne)).ne heq

