import OMAStatements.S_mo_331142
import Mathlib

open Matrix in
open scoped MatrixGroups in
theorem Y331142_bc {k : Type} [Field k] (A : SL(2, k)) :
    ((OMA.S_mo_331142.block A : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      !![A 0 0, 0, A 0 1; 0, 1, 0; A 1 0, 0, A 1 1] := rfl

open Matrix in
open scoped MatrixGroups in
theorem Y331142_rc {k : Type} [Field k] (x : k) :
    ((OMA.S_mo_331142.root x : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = !![1, 0, x; 0, 1, 0; 0, 0, 1] := rfl

open Matrix in
open scoped MatrixGroups in
theorem Y331142_uc (k : Type) [Field k] :
    ((OMA.S_mo_331142.upper k : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := rfl

open Matrix in
open scoped MatrixGroups in
noncomputable def Y331142_i (k : Type) [Field k] : SL(2, k) →* SL(3, k) where
  toFun := OMA.S_mo_331142.block
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y331142_bc]
  map_mul' A B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y331142_bc, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three]

open Matrix in
open scoped MatrixGroups in
noncomputable def Y331142_u (k : Type) [Field k] : Multiplicative k →* SL(3, k) where
  toFun x := OMA.S_mo_331142.root (Multiplicative.toAdd x)
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y331142_rc]
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y331142_rc, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, add_comm]

open Matrix in
open scoped MatrixGroups in
theorem Y331142_iap (k : Type) [Field k] (A : SL(2, k)) : Y331142_i k A = OMA.S_mo_331142.block A := rfl

open Matrix in
open scoped MatrixGroups in
theorem Y331142_uap (k : Type) [Field k] (x : Multiplicative k) :
    Y331142_u k x = OMA.S_mo_331142.root (Multiplicative.toAdd x) := rfl

open Matrix in
open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  refine ⟨Y331142_i k, Y331142_u k, fun A => rfl, fun x => rfl, ?_, ?_, ?_⟩
  · intro A B h
    have h' := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k)) h
    ext i j
    have e00 := congrFun (congrFun h' 0) 0
    have e02 := congrFun (congrFun h' 0) 2
    have e20 := congrFun (congrFun h' 2) 0
    have e22 := congrFun (congrFun h' 2) 2
    simp [Y331142_iap, Y331142_bc] at e00 e02 e20 e22
    fin_cases i <;> fin_cases j <;> simpa
  · intro x y h
    have h' := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 0 2) h
    have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      simpa [Y331142_uap, Y331142_rc] using h'
    exact this
  · intro M
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      rw [mul_inv_eq_iff_eq_mul] at hB
      have h' := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k)) hB
      rw [← hA] at h'
      have e01 := congrFun (congrFun h' 0) 1
      have e21 := congrFun (congrFun h' 2) 1
      have e12 := congrFun (congrFun h' 1) 2
      have e10 := congrFun (congrFun h' 1) 0
      have e22 := congrFun (congrFun h' 2) 2
      simp [Y331142_iap, Y331142_bc, Y331142_uc, Matrix.mul_apply,
        Matrix.SpecialLinearGroup.coe_mul, Fin.sum_univ_three] at e01 e21 e12 e10 e22
      refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
      rw [← hA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Y331142_iap, Y331142_uap, Y331142_bc, Y331142_rc] <;>
        first | exact e01 | exact e21 | exact e12.symm.trans e22
    · rintro ⟨x, rfl⟩
      let A : SL(2, k) := ⟨!![1, Multiplicative.toAdd x; 0, 1], by simp [Matrix.det_fin_two]⟩
      have hA : Y331142_i k A = Y331142_u k x := by
        rw [Y331142_iap, Y331142_uap]
        ext i j
        rw [Y331142_bc, Y331142_rc]
        fin_cases i <;> fin_cases j <;> simp [A]
      refine ⟨⟨A, hA⟩, ⟨A, ?_⟩⟩
      rw [mul_inv_eq_iff_eq_mul, hA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Y331142_uap, Y331142_rc, Y331142_uc, Matrix.mul_apply,
          Matrix.SpecialLinearGroup.coe_mul, Fin.sum_univ_three]
