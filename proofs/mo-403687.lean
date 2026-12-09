import OMAStatements.S_mo_403687
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  let f := (LinearEquiv.toSpanNonzeroSingleton K V x hx).symm ≪≫ₗ LinearEquiv.toSpanNonzeroSingleton K V y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨x, Submodule.mem_span_singleton_self x⟩
  have h2 : f ⟨x, Submodule.mem_span_singleton_self x⟩ = ⟨y, Submodule.mem_span_singleton_self y⟩ := by
    simp only [f, LinearEquiv.trans_apply]
    rw [← LinearEquiv.toSpanNonzeroSingleton_one K V x hx, LinearEquiv.symm_apply_apply,
      LinearEquiv.toSpanNonzeroSingleton_one]
  calc g x = (f ⟨x, Submodule.mem_span_singleton_self x⟩ : V) := h1.symm
    _ = y := by rw [h2]
