import OMAStatements.S_mo_316655
open OMA.S_mo_316655
open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_316655.main := by
  intro X Y f hf
  rw [← IsImmersion.isImmersion_iff_exists]
  constructor
  · intro h
    exact Scheme.Hom.isLocallyClosed_range f
  · intro h
    exact { toIsPreimmersion := hf, isLocallyClosed_range := h }
