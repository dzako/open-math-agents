import OMAStatements.S_mo_304683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304683.main := by
  intro M V W _ _ _ f φ Φ hf hφ hΦ
  refine ⟨fun y => φ (f (hΦ.toHomeomorph.symm y)), ?_, ?_⟩
  · exact hφ.comp (hf.comp hΦ.toHomeomorph.symm.continuous)
  · intro x
    have h : hΦ.toHomeomorph.symm ⟨Φ x, ⟨x, rfl⟩⟩ = x := hΦ.toHomeomorph.symm_apply_apply x
    simp only [h]
