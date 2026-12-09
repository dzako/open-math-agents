import OMAStatements.S_arxiv_2601_14193
import Mathlib

namespace OMA.P_arxiv_2601_14193

open scoped ZeroAtInfty

theorem solution_main : type_of% @OMA.S_arxiv_2601_14193.main := by
  intro X _ _ _ M h
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun μ : M => (μ : C₀(X, ℂ) →L[ℂ] ℂ))
    (fun f => by
      obtain ⟨C, hC⟩ := h f
      exact ⟨C, fun μ => hC μ.1 μ.2⟩)
  exact ⟨C, fun μ hμ => hC ⟨μ, hμ⟩⟩

end OMA.P_arxiv_2601_14193

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main :=
  OMA.P_arxiv_2601_14193.solution_main
