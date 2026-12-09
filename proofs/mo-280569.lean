import OMAStatements.S_mo_280569
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_280569.main := by
  intro C _ _ D _ _ A F _ _ G _ _ adj hA
  have hW : (fun _ _ f => A (kernel f) ∧ A (cokernel f) : MorphismProperty C) =
      (MorphismProperty.isomorphisms D).inverseImage F := by
    ext X Y f
    simp only [MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff, hA]
    rw [(PreservesKernel.iso F f).isZero_iff, (PreservesCokernel.iso F f).isZero_iff,
      ← Preadditive.mono_iff_isZero_kernel, ← Preadditive.epi_iff_isZero_cokernel]
    constructor
    · rintro ⟨h1, h2⟩
      exact isIso_of_mono_of_epi _
    · intro h
      exact ⟨inferInstance, inferInstance⟩
  rw [hW]
  exact adj.isLocalization
