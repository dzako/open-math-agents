import OMAStatements.S_mo_370196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  unfold RingHom.Flat
  refine (@Module.Flat.iff_forall_isTrivialRelation R R _ _ (frobenius R p).toAlgebra.toModule).trans ?_
  constructor
  · intro H n a x hx
    obtain ⟨k, b, y, h1, h2⟩ := H hx
    exact ⟨k, b, y, h1, h2⟩
  · intro H l f x hx
    obtain ⟨k, b, y, h1, h2⟩ := H l f x hx
    exact ⟨k, b, y, h1, h2⟩
