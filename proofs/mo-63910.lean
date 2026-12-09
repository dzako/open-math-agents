import OMAStatements.S_mo_63910

namespace OMA.Aux_mo63910

universe u v

lemma proj_of_flat (R : Type u) (N : Type v) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Flat R N] :
    Module.Projective R N := by
  have := Module.finitePresentation_of_finite R N
  exact Module.Flat.projective_of_finitePresentation

lemma dual_fin (R : Type u) (N : Type v) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite R (Module.Dual R N) := inferInstance

end OMA.Aux_mo63910

open OMA.Aux_mo63910 in
theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  constructor
  · intro h
    have := dual_fin R M
    have h1 : Module.Projective R (Module.Dual R M) := proj_of_flat R _
    have : Module.Projective R (Module.Dual R (Module.Dual R M)) := inferInstance
    infer_instance
  · intro h
    have := dual_fin R M
    have := dual_fin R (Module.Dual R M)
    have h2 : Module.Projective R (Module.Dual R (Module.Dual R M)) := proj_of_flat R _
    have := dual_fin R (Module.Dual R (Module.Dual R M))
    have h3 : Module.Projective R (Module.Dual R (Module.Dual R (Module.Dual R M))) :=
      inferInstance
    have h4 : Module.Projective R (Module.Dual R M) :=
      Module.Projective.of_split (Module.Dual.eval R (Module.Dual R M))
        (Module.Dual.eval R M).dualMap (by ext f x; rfl)
    infer_instance
