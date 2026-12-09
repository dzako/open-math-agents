import OMAStatements.S_arxiv_1812_10258
import Mathlib

open OMA.S_arxiv_1812_10258

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc
  subst hc
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [changeCoordinates]
  · intro x y
    simp only [changeCoordinates, multiply, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.mk.injEq]
    exact ⟨trivial, by ring⟩
  · intro x
    simp only [tensorChange, comultiply, changeCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, trivial, trivial, by ring⟩
  · intro x
    simp [changeCoordinates, ← mul_assoc]
  · intro b x
    simp [changeCoordinates, mul_assoc]
