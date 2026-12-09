import OMAStatements.S_mo_431352
import Mathlib

open OMA.S_mo_431352 in
theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hBs hBi
  constructor
  · rintro ⟨A, hBA, hAs, hAi, hAspan⟩
    have hU : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
    have hAi' : LinearIndepOn R id (B ∪ (A \ B)) := by rw [hU]; exact hAi
    obtain ⟨-, hCi, hdisj⟩ := (linearIndepOn_id_union_iff Set.disjoint_sdiff_right).mp hAi'
    refine ⟨Submodule.span R (A \ B), A \ B, ⟨hdisj, ?_⟩, ?_, hCi, rfl⟩
    · rw [codisjoint_iff, ← Submodule.span_union, hU, hAspan]
    · intro g x hx
      refine ⟨hAs g x hx.1, fun hgx => hx.2 ?_⟩
      have := hBs g⁻¹ _ hgx
      have e : ρ g⁻¹ (ρ g x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rwa [e] at this
  · rintro ⟨N, C, hcompl, hCs, hCi, hCspan⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · intro g x hx
      rcases hx with hx | hx
      · exact Or.inl (hBs g x hx)
      · exact Or.inr (hCs g x hx)
    · apply hBi.id_union hCi
      rw [hCspan]; exact hcompl.disjoint
    · rw [Submodule.span_union, hCspan]; exact hcompl.sup_eq_top
