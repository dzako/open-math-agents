import OMAStatements.S_arxiv_2104_01251
import Mathlib

open OMA.S_arxiv_2104_01251 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01251.main := by
  intro C _ μ hμ G _ a longitude ρ L M h
  constructor
  · rintro ⟨R, hR, -⟩
    have h1 := congrArg (fun f => f (a false μ)) (hR false)
    have h2 := congrArg (fun f => f (a true μ)) (hR true)
    simp only [MonoidHom.coe_comp, Function.comp_apply,
      Monoid.PushoutI.of_apply_eq_base] at h1 h2
    rw [← h1, ← h2]
  · intro heq
    have hf : ∀ i, (ρ i).comp (a i) = (ρ false).comp (a false) := by
      intro i
      cases i
      · rfl
      · ext c
        obtain ⟨k, rfl⟩ := hμ c
        simp only [MonoidHom.coe_comp, Function.comp_apply, map_zpow]
        rw [heq]
    refine ⟨Monoid.PushoutI.lift ρ ((ρ false).comp (a false)) hf, ?_, ?_⟩
    · intro i
      ext g
      simp
    · obtain ⟨hf1, hf2, hf3, hf4⟩ := h false
      obtain ⟨ht1, ht2, ht3, ht4⟩ := h true
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [map_mul, Monoid.PushoutI.lift_of, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply, Fin.sum_univ_two]
        rw [hf1, ht1]; ring
      · simp only [Monoid.PushoutI.lift_base, MonoidHom.coe_comp, Function.comp_apply]
        exact hf2
      · simp only [map_mul, Monoid.PushoutI.lift_of, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply, Fin.sum_univ_two]
        rw [ht1, hf3, ht3]; ring
      · simp only [Monoid.PushoutI.lift_base, MonoidHom.coe_comp, Function.comp_apply]
        exact hf4
