import OMAStatements.S_mo_468796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468796.main := by
  intro M _ _ _ _ hpos
  have hι : StrictMono (Algebra.GrothendieckAddGroup.of (M := M)) := by
    intro a b hab
    show (AddLocalization.addMonoidOf ⊤).toAddMonoidHom a <
      (AddLocalization.addMonoidOf ⊤).toAddMonoidHom b
    simp only [AddSubmonoid.LocalizationMap.toAddMonoidHom_apply,
      ← AddLocalization.mk_zero_eq_addMonoidOf_mk]
    rw [AddLocalization.mk_lt_mk]
    simpa using hab
  obtain ⟨f, hfinj, -⟩ := hahnEmbedding_isOrderedAddMonoid (Algebra.GrothendieckAddGroup M)
  have hf : StrictMono f := (OrderHomClass.monotone f).strictMono_of_injective hfinj
  refine ⟨_, inferInstance, f.toAddMonoidHom.comp Algebra.GrothendieckAddGroup.of, ?_, ?_⟩
  · exact hf.comp hι
  · intro a
    have h0 : (f.toAddMonoidHom.comp Algebra.GrothendieckAddGroup.of) 0 = 0 := map_zero _
    rw [← h0]
    exact (hf.comp hι).monotone (hpos a)
