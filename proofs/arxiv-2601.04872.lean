import OMAStatements.S_arxiv_2601_04872
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hs
  have htop : J ⊔ H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh⟩ := hs (g : Γ ⧸ J)
    rw [QuotientGroup.eq] at hh
    have e : g = h.val * (h.val⁻¹ * g) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right h.2) (Subgroup.mem_sup_left hh)
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right (H := J) (K := H), htop,
    Subgroup.relIndex_top_right]
