import OMAStatements.S_mo_419873

open CategoryTheory CategoryTheory.PreGaloisCategory

universe u v w u' v'

lemma OMA.autIsoContinuous {C : Type u} [Category.{v} C]
    {F G : C ⥤ FintypeCat.{w}} (h : F ≅ G) :
    Continuous (Aut.autMulEquivOfIso h) := by
  rw [Topology.IsInducing.continuous_iff (autEmbedding_isClosedEmbedding G).isInducing,
    continuous_pi_iff]
  intro X
  change Continuous fun a =>
    Aut.autMulEquivOfIso (h.app X) (autEmbedding F a X)
  fun_prop

lemma OMA.autWhiskerContinuous {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D]
    (e : C ≌ D) (G : D ⥤ FintypeCat.{w}) :
    Continuous (((Functor.whiskeringLeft C D FintypeCat).obj e.functor).mapAut G) := by
  rw [Topology.IsInducing.continuous_iff
    (autEmbedding_isClosedEmbedding (e.functor ⋙ G)).isInducing, continuous_pi_iff]
  intro X
  change Continuous fun a => autEmbedding G a (e.functor.obj X)
  fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  constructor
  · intro C D _ _ _ _ F G _ _ e h
    let q := (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft C D FintypeCat).obj e.functor)).autMulEquivOfFullyFaithful G
    let r := q.trans (Aut.autMulEquivOfIso h)
    have hc : Continuous r := (OMA.autIsoContinuous h).comp (OMA.autWhiskerContinuous e G)
    exact ⟨{ r with
      continuous_toFun := hc
      continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 hc }⟩
  · infer_instance
