import OMAStatements.S_mo_321209
import Mathlib

/-!
Take `L = Fin 2 → ℂ` with the commutator bracket of this commutative algebra: it is abelian, so it
is not semisimple (a semisimple abelian Lie algebra is trivial). Every element of `L` acts by zero
on `L ⊗ (L ⊗ L)`, so the invariant submodule is everything, of dimension `2 * (2 * 2) = 8`.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  let _ : LieRing (Fin 2 → ℂ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (Fin 2 → ℂ) := LieAlgebra.ofAssociativeAlgebra
  have t1 : LieModule.IsTrivial (Fin 2 → ℂ) (Fin 2 → ℂ) := ⟨fun x m => by
    show x * m - m * x = 0
    rw [mul_comm, sub_self]⟩
  have t2 : LieModule.IsTrivial (Fin 2 → ℂ) ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) := ⟨fun x m => by
    induction m using TensorProduct.induction_on with
    | zero => exact lie_zero x
    | tmul a b =>
      rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero _ _ x a,
        trivial_lie_zero _ _ x b, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    | add a b ha hb => rw [lie_add, ha, hb, add_zero]⟩
  have t3 : LieModule.IsTrivial (Fin 2 → ℂ)
      ((Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) := ⟨fun x m => by
    induction m using TensorProduct.induction_on with
    | zero => exact lie_zero x
    | tmul a b =>
      rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero _ _ x a,
        trivial_lie_zero _ _ x b, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    | add a b ha hb => rw [lie_add, ha, hb, add_zero]⟩
  have key : Module.Finite ℂ (Fin 2 → ℂ) ∧ ¬ LieAlgebra.IsSemisimple ℂ (Fin 2 → ℂ) ∧
      Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ (Fin 2 → ℂ)
        ((Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))) = 8 := by
    refine ⟨inferInstance, fun hs => ?_, ?_⟩
    · have : Subsingleton (Fin 2 → ℂ) :=
        LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian (R := ℂ) (L := Fin 2 → ℂ)
      exact one_ne_zero (congrFun (Subsingleton.elim (1 : Fin 2 → ℂ) 0) 0)
    · rw [(LieModule.isTrivial_iff_max_triv_eq_top ℂ (Fin 2 → ℂ) _).1 t3,
        (LieModuleEquiv.ofTop ℂ (Fin 2 → ℂ) _).toLinearEquiv.finrank_eq,
        Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_fin_fun]
  exact ⟨Fin 2 → ℂ, _, _, key⟩
