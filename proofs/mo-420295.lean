import OMAStatements.S_mo_420295
import Mathlib

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  constructor
  · constructor
    · intro h
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs (Y := k) (Ext.mk₀ φ)
        (show 1 + 0 = 1 by decide) h
      obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective s.X₂ k).2 x₂
      rw [Ext.mk₀_comp_mk₀] at hx₂
      exact ⟨ψ, (Ext.mk₀_bijective s.X₁ k).1 hx₂⟩
    · rintro ⟨ψ, rfl⟩
      rw [← Ext.mk₀_comp_mk₀]
      exact hs.extClass_comp_assoc (Ext.mk₀ ψ)
  · intro ψ₀ hψ₀ ψ hψ
    haveI := hs.epi_g
    have hk : s.f ≫ (ψ - ψ₀) = 0 := by
      rw [Preadditive.comp_sub, hψ, hψ₀, sub_self]
    refine ⟨hs.exact.desc (ψ - ψ₀) hk, ?_, ?_⟩
    · show ψ = ψ₀ + s.g ≫ hs.exact.desc (ψ - ψ₀) hk
      rw [hs.exact.g_desc]
      abel
    · intro θ hθ
      have hθ' : s.g ≫ θ = ψ - ψ₀ := by
        rw [hθ]
        abel
      rw [← cancel_epi s.g, hs.exact.g_desc]
      exact hθ'
