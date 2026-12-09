import OMAStatements.S_mo_450773
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hl hr
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hbx : b x ≠ 0 := by
      intro h
      exact hx (b.injective (h.trans (map_zero b).symm))
    exact a.bijective.comp ((hl (b x) hbx).comp c.bijective)
  · have hcy : c y ≠ 0 := by
      intro h
      exact hy (c.injective (h.trans (map_zero c).symm))
    exact a.bijective.comp ((hr (c y) hcy).comp b.bijective)
