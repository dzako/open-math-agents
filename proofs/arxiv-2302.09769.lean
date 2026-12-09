import OMAStatements.S_arxiv_2302_09769
import Mathlib

open OMA.S_arxiv_2302_09769
open scoped TensorProduct
open Coalgebra TensorProduct

private lemma isAbelianExtension_self : IsAbelianExtension ℂ ℂ := by
  refine ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    BialgHom.id ℂ ℂ, BialgHom.id ℂ ℂ, Function.injective_id, Function.surjective_id, ?_, ?_⟩
  · ext a
    simp only [BialgHom.coe_id, Set.range_id, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    change TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (comul (R := ℂ) a) = a ⊗ₜ[ℂ] (1 : ℂ)
    rw [TensorProduct.map_id, LinearMap.id_apply]
    have h1 : comul (R := ℂ) (1 : ℂ) = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := Bialgebra.comul_one
    have ha : a = a • (1 : ℂ) := by simp
    conv_lhs => rw [ha, map_smul, h1, smul_tmul']
    simp
  · have hker : (BialgHom.id ℂ ℂ).toLinearMap.ker = ⊥ := LinearMap.ker_id
    rw [hker]
    symm
    rw [Submodule.span_eq_bot]
    rintro x ⟨a, z, hz, rfl⟩
    have hz0 : z = 0 := by
      have h1 : counit (R := ℂ) (1 : ℂ) = 1 := Bialgebra.counit_one
      have hz' : z = z • (1 : ℂ) := by simp
      rw [hz', map_smul, h1, smul_eq_mul, mul_one] at hz
      exact hz
    simp [hz0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09769.main) := by
  intro hmain
  let M : YetterDrinfeld (k := ℂ) (A := ℂ) (V := PUnit) :=
    { action :=
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _ }
      coaction := 0
      counital := fun _ => Subsingleton.elim _ _
      coassociative := fun _ => Subsingleton.elim _ _
      compatibility := fun _ _ => Subsingleton.elim _ _ }
  obtain ⟨n, b, _, hn, _⟩ := hmain ℂ inferInstance inferInstance inferInstance
    ℂ inferInstance inferInstance inferInstance isAbelianExtension_self
    PUnit inferInstance inferInstance inferInstance M
  have hfin : Module.finrank ℂ PUnit = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have h0 : Module.finrank ℂ PUnit = 0 := Module.finrank_zero_of_subsingleton
  omega
