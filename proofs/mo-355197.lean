import OMAStatements.S_mo_355197
import Mathlib

/-!
Use the basis `h = diag(1,-1)`, `e = E₀₁`, `f = E₁₀` of `sl(2)`. Reading the antisymmetry identity
entrywise on the pairs `(h,e)`, `(h,f)`, `(e,f)`, together with the trace conditions, forces all the
entries of `α h`, `α e`, `α f` to vanish. Every trace-zero `X` equals `X₀₀ h + X₀₁ e + X₁₀ f`,
so `α X = 0` by linearity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355197.main := by
  intro α H
  have tr : ∀ M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, M.val 0 0 + M.val 1 1 = 0 := by
    intro M
    have hM := M.property
    change Matrix.trace M.val = 0 at hM
    rwa [Matrix.trace_fin_two] at hM
  have hz : ∀ M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ,
      M.val 0 0 = 0 → M.val 0 1 = 0 → M.val 1 0 = 0 → M = 0 := by
    intro M h1 h2 h3
    have h4 : M.val 1 1 = 0 := by linear_combination tr M - h1
    apply Subtype.ext
    change M.val = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  have mem : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M 0 0 + M 1 1 = 0 →
      M ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
    intro M hM
    change Matrix.trace M = 0
    rwa [Matrix.trace_fin_two]
  obtain ⟨h, hh⟩ : ∃ h : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, h.val = !![1, 0; 0, -1] :=
    ⟨⟨!![1, 0; 0, -1], mem _ (by simp)⟩, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, e.val = !![0, 1; 0, 0] :=
    ⟨⟨!![0, 1; 0, 0], mem _ (by simp)⟩, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, f.val = !![0, 0; 1, 0] :=
    ⟨⟨!![0, 0; 1, 0], mem _ (by simp)⟩, rfl⟩
  have E1 : (α h).val * e.val - e.val * (α h).val + (h.val * (α e).val - (α e).val * h.val) = 0 :=
    congrArg Subtype.val (H h e)
  have E2 : (α h).val * f.val - f.val * (α h).val + (h.val * (α f).val - (α f).val * h.val) = 0 :=
    congrArg Subtype.val (H h f)
  have E3 : (α e).val * f.val - f.val * (α e).val + (e.val * (α f).val - (α f).val * e.val) = 0 :=
    congrArg Subtype.val (H e f)
  rw [hh, he] at E1
  rw [hh, hf] at E2
  rw [he, hf] at E3
  have a1 := congrFun (congrFun E1 0) 0
  have a2 := congrFun (congrFun E1 0) 1
  have a3 := congrFun (congrFun E1 1) 0
  have b1 := congrFun (congrFun E2 0) 0
  have b2 := congrFun (congrFun E2 0) 1
  have b3 := congrFun (congrFun E2 1) 0
  have c1 := congrFun (congrFun E3 0) 0
  have c2 := congrFun (congrFun E3 0) 1
  have c3 := congrFun (congrFun E3 1) 0
  have ta := tr (α h)
  have tb := tr (α e)
  have tc := tr (α f)
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at a1 a2 a3 b1 b2 b3 c1 c2 c3
  have hA : α h = 0 := hz _ (by grind) (by grind) (by grind)
  have hB : α e = 0 := hz _ (by grind) (by grind) (by grind)
  have hC : α f = 0 := hz _ (by grind) (by grind) (by grind)
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.zero_apply]
  have hX : X = X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f := by
    have h11 : X.val 1 1 = - X.val 0 0 := by linear_combination tr X
    apply Subtype.ext
    change X.val = X.val 0 0 • h.val + X.val 0 1 • e.val + X.val 1 0 • f.val
    rw [hh, he, hf]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
  rw [hX, map_add, map_add, map_smul, map_smul, map_smul, hA, hB, hC]
  simp
