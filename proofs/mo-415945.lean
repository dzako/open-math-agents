import OMAStatements.S_mo_415945
import Mathlib

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_415945.main := by
  intro L _ _ _ hodd
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff]
  set φ := v.embedding
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (ComplexEmbedding.conjugate φ) (by ext; simp)
  have hc : ComplexEmbedding.IsConj (k := ℚ) φ σ.symm := hσ.symm
  by_contra hr
  have hne : σ.symm ≠ 1 := (ComplexEmbedding.isConj_ne_one_iff hc).mpr hr
  have h2 := ComplexEmbedding.orderOf_isConj_two_of_ne_one hc hne
  have hd : orderOf σ.symm ∣ Nat.card (L ≃ₐ[ℚ] L) := orderOf_dvd_natCard _
  rw [h2] at hd
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
