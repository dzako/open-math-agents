import OMAStatements.S_arxiv_2606_02921

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hAlt hND K
  have hRefl : B.IsRefl := hAlt.isRefl
  constructor
  · intro hK
    obtain ⟨S, ⟨hKS, hSiso⟩, hmax⟩ :=
      (wellFounded_gt (α := Submodule ℂ V)).has_min
        {S | B.orthogonal K ≤ S ∧ S ≤ B.orthogonal S}
        ⟨B.orthogonal K, le_rfl, LinearMap.BilinForm.orthogonal_le hK⟩
    have horth : B.orthogonal S ≤ S := by
      intro v hv
      by_contra hvS
      apply hmax (S ⊔ Submodule.span ℂ {v})
      · refine ⟨le_trans hKS le_sup_left, ?_⟩
        intro a ha b hb
        rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv
        obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨t, ht, u, hu, rfl⟩ := Submodule.mem_sup.mp hb
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hu
        have h1 : B t s = 0 := hSiso hs t ht
        have h2 : B t v = 0 := hv t ht
        have h3 : B v s = 0 := hRefl _ _ (hv s hs)
        have h4 : B v v = 0 := hAlt.self_eq_zero v
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          h1, h2, h3, h4, mul_zero, add_zero]
      · refine lt_of_le_of_ne le_sup_left ?_
        intro hEq
        apply hvS
        rw [hEq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hSeq : S = B.orthogonal S := le_antisymm hSiso horth
    refine ⟨S, ?_, hSeq⟩
    rw [hSeq]
    calc B.orthogonal S ≤ B.orthogonal (B.orthogonal K) :=
          LinearMap.BilinForm.orthogonal_le hKS
      _ = K := LinearMap.BilinForm.orthogonal_orthogonal hND hRefl K
  · rintro ⟨S, hSK, hS⟩
    calc B.orthogonal K ≤ B.orthogonal S := LinearMap.BilinForm.orthogonal_le hSK
      _ = S := hS.symm
      _ ≤ K := hSK
