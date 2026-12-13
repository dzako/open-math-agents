import OMAReductions.R_arxiv_2611_03427_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2611_03427_R1.H1 := by
  intro l r u hl hr width hu
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  by_cases h : 0 ≤ l+r
  · exact ⟨u+1,⟨by linarith,by linarith⟩,Or.inr (by ring)⟩
  · exact ⟨u-1,⟨by linarith,by linarith⟩,Or.inl (by ring)⟩
