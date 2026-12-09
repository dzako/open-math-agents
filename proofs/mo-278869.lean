import OMAStatements.S_mo_278869
import Mathlib

open OMA.S_mo_278869

namespace OMA.P_mo_278869

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {M₁ M₂ : IntermediateField F K}

private theorem cylinder_closed (γ : M₁ ≃ₐ[F] M₂)
    [∀ L : FiniteGaloisIntermediateField F K, TopologicalSpace (L ≃ₐ[F] L)]
    [∀ L : FiniteGaloisIntermediateField F K, DiscreteTopology (L ≃ₐ[F] L)]
    (N : FiniteGaloisIntermediateField F K) : IsClosed (Cylinder γ N) := by
  letI : TopologicalSpace K := ⊥
  haveI : DiscreteTopology K := ⟨rfl⟩
  have eval_continuous (L : FiniteGaloisIntermediateField F K) (x : L) :
      Continuous (fun σ : Family F K => (σ L x : K)) :=
    (continuous_of_discreteTopology : Continuous (fun τ : L ≃ₐ[F] L => (τ x : K))).comp
      (continuous_apply L)
  simp only [Cylinder, CompatibleBelow, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun x => isClosed_iInter fun _ => ?_).inter ?_
  · exact isClosed_eq (eval_continuous N x) continuous_const
  · exact isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_eq (eval_continuous L x) (eval_continuous N _)

-- Extend the restriction of γ inside a single finite Galois intermediate field.
private theorem extend_on_intersection (γ : M₁ ≃ₐ[F] M₂) (N : FiniteGaloisIntermediateField F K) :
    ∃ τ : N ≃ₐ[F] N, ∀ (x : N) (hx : (x : K) ∈ M₁),
      (τ x : K) = (γ ⟨(x : K), hx⟩ : K) := by
  let E := N.toIntermediateField ⊓ M₁
  let incl : E →ₐ[F] N := IntermediateField.inclusion inf_le_left
  let f : E →ₐ[F] K := M₂.val.comp (γ.toAlgHom.comp (IntermediateField.inclusion inf_le_right))
  have hmem (z : E) : f z ∈ N.toIntermediateField := by
    have hint : IsIntegral F (f z) := (Algebra.IsIntegral.isIntegral z).map f
    apply hint.mem_intermediateField_of_minpoly_splits
    rw [minpoly.algHom_eq f f.injective, ← minpoly.algHom_eq incl incl.injective]
    exact Normal.splits (inferInstance : Normal F N) (incl z)
  let fN : E →ₐ[F] N := f.codRestrict N.toIntermediateField.toSubalgebra hmem
  letI : Algebra E N := incl.toRingHom.toAlgebra
  haveI : IsScalarTower F E N := IsScalarTower.of_algebraMap_eq fun r => (incl.commutes r).symm
  let τ : N ≃ₐ[F] N := AlgEquiv.ofBijective (fN.liftNormal N) (AlgHom.normal_bijective F N N _)
  refine ⟨τ, ?_⟩
  intro x hx
  let z : E := ⟨(x : K), ⟨x.property, hx⟩⟩
  exact congrArg (fun a : N => (a : K)) (fN.liftNormal_commutes N z)

private theorem finite_intersections (γ : M₁ ≃ₐ[F] M₂) (s : Finset (FiniteGaloisIntermediateField F K)) :
    (⋂ N ∈ s, Cylinder γ N).Nonempty := by
  classical
  let N := s.sup id
  obtain ⟨τ, hτ⟩ := extend_on_intersection γ N
  let r (L : FiniteGaloisIntermediateField F K) (h : L ≤ N) : L →ₐ[F] K :=
    N.toIntermediateField.val.comp (τ.toAlgHom.comp (IntermediateField.inclusion
      (show L.toIntermediateField ≤ N.toIntermediateField from h)))
  let σ : Family F K := fun L => if h : L ≤ N then (r L h).restrictNormal' L else 1
  have agrees (L : FiniteGaloisIntermediateField F K) (h : L ≤ N) (x : L) :
      (σ L x : K) = (τ (IntermediateField.inclusion
        (show L.toIntermediateField ≤ N.toIntermediateField from h) x) : K) := by
    dsimp only [σ]
    rw [dif_pos h]
    exact AlgHom.restrictNormal_commutes (r L h) L x
  refine ⟨σ, Set.mem_iInter.2 (fun U => Set.mem_iInter.2 (fun hU => ?_))⟩
  have hUN : U ≤ N := Finset.le_sup (f := id) hU
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (agrees U hUN x).trans (hτ _ hx)
  · intro L hLU x
    let y : U := IntermediateField.inclusion
      (show L.toIntermediateField ≤ U.toIntermediateField from hLU) x
    refine (agrees L (hLU.trans hUN) x).trans ?_
    simpa only [y, IntermediateField.inclusion_inclusion] using (agrees U hUN y).symm

end OMA.P_mo_278869

open OMA.P_mo_278869

theorem OMA.solution : type_of% @OMA.S_mo_278869.main := by
  intro F K _ _ _ _ M₁ M₂ γ
  letI : ∀ L : FiniteGaloisIntermediateField F K, TopologicalSpace (L ≃ₐ[F] L) := fun _ => ⊥
  haveI : ∀ L : FiniteGaloisIntermediateField F K, DiscreteTopology (L ≃ₐ[F] L) := fun _ => ⟨rfl⟩
  refine ⟨cylinder_closed γ, finite_intersections γ, ?_⟩
  intro σ hσ N
  exact (Set.mem_iInter.1 hσ N).2
