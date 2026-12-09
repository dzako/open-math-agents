import OMAStatements.S_mo_433948
import Mathlib

namespace OMA.P433948

open OMA.S_mo_433948 MvPolynomial

noncomputable def rho {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G ≃g G) →* (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun σ := MvPolynomial.renameEquiv ℂ σ.toEquiv
  map_one' := by
    apply AlgEquiv.ext
    intro p
    simp only [MvPolynomial.renameEquiv_apply, AlgEquiv.one_apply]
    exact (congrArg (fun f => rename f p) rfl).trans (rename_id_apply p)
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro p
    simp only [MvPolynomial.renameEquiv_apply, AlgEquiv.mul_apply, rename_rename]
    rfl

theorem fg_invariant {n : ℕ} (G : SimpleGraph (Fin n)) :
    (⊤ : Subalgebra ℂ (invariantSubalgebra G)).FG := by
  letI : MulSemiringAction (G ≃g G) (MvPolynomial (Fin n) ℂ) :=
    MulSemiringAction.compHom _ (rho G)
  have hsmul : ∀ (σ : G ≃g G) (p : MvPolynomial (Fin n) ℂ), σ • p = rename σ p := fun σ p => rfl
  haveI : SMulCommClass (G ≃g G) (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) := by
    constructor
    intro σ a b
    rw [hsmul, hsmul, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, a.2 σ]
  haveI : Algebra.IsInvariant (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) (G ≃g G) := by
    constructor
    intro b hb
    exact ⟨⟨b, fun σ => by rw [← hsmul]; exact hb σ⟩, rfl⟩
  haveI : Finite (G ≃g G) := by
    have : Function.Injective (fun σ : G ≃g G => (σ : Fin n → Fin n)) := by
      intro σ τ h
      exact RelIso.ext (congrFun h)
    exact Finite.of_injective _ this
  haveI : Algebra.IsIntegral (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) :=
    Algebra.IsInvariant.isIntegral (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) (G ≃g G)
  haveI : Algebra.FiniteType (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : Module.Finite (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) :=
    Algebra.IsIntegral.finite
  exact fg_of_fg_of_fg ℂ (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ)
    (Algebra.FiniteType.out) (Module.Finite.fg_top) Subtype.val_injective

theorem exists_gens {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ S : Finset (MvPolynomial (Fin n) ℂ), (∀ p ∈ S, p ∈ invariantSubalgebra G) ∧
      Algebra.adjoin ℂ (S : Set (MvPolynomial (Fin n) ℂ)) = invariantSubalgebra G := by
  classical
  obtain ⟨t, ht⟩ := fg_invariant G
  refine ⟨t.image Subtype.val, fun p hp => ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact a.2
  · have h := congrArg (Subalgebra.map (invariantSubalgebra G).val) ht
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val] at h
    rw [Finset.coe_image]
    exact h

end OMA.P433948

open OMA.S_mo_433948 OMA.P433948 in
theorem OMA.solution : type_of% @OMA.S_mo_433948.main := by
  intro n
  classical
  choose S hS using fun G : SimpleGraph (Fin n) => exists_gens G
  refine ⟨Finset.univ.sup fun G => (S G).sup MvPolynomial.totalDegree, fun G => ⟨S G, fun p hp => ⟨(hS G).1 p hp, ?_⟩, (hS G).2⟩⟩
  exact (Finset.le_sup (f := MvPolynomial.totalDegree) hp).trans
    (Finset.le_sup (f := fun G => (S G).sup MvPolynomial.totalDegree) (Finset.mem_univ G))
