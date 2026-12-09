import OMAStatements.S_arxiv_2103_06930

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  refine le_antisymm ?_ ?_
  · exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr inf_le_left))
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have h_pow : ∃ n : ℕ, 0 < n ∧ k ^ n ∈ U := by
      by_contra! h_no
      have h_inj : Function.Injective (fun n : ℕ => ((k ^ n : G) : G ⧸ U)) := by
        intro a b h_eq
        rcases lt_trichotomy a b with hab | rfl | hab
        · exfalso
          apply h_no (b - a) (Nat.sub_pos_of_lt hab)
          rw [QuotientGroup.eq] at h_eq
          have hkb : k ^ b = k ^ a * k ^ (b - a) := by
            rw [← pow_add, Nat.add_sub_cancel' hab.le]
          rwa [hkb, inv_mul_cancel_left] at h_eq
        · rfl
        · exfalso
          apply h_no (a - b) (Nat.sub_pos_of_lt hab)
          have h_eq' := h_eq.symm
          rw [QuotientGroup.eq] at h_eq'
          have hka : k ^ a = k ^ b * k ^ (a - b) := by
            rw [← pow_add, Nat.add_sub_cancel' hab.le]
          rwa [hka, inv_mul_cancel_left] at h_eq'
      have : Finite ℕ := Finite.of_injective _ h_inj
      exact not_finite ℕ
    obtain ⟨n, hn_pos, hknU⟩ := h_pow
    have hknKU : k ^ n ∈ K ⊓ U := ⟨K.pow_mem hk n, hknU⟩
    have h_mem : OMA.S_arxiv_2103_06930.classOf (k ^ n) ∈
        Submodule.span ℚ (OMA.S_arxiv_2103_06930.classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ n, hknKU, rfl⟩
    have h_class : OMA.S_arxiv_2103_06930.classOf (k ^ n) =
        (n : ℚ) • OMA.S_arxiv_2103_06930.classOf k := by
      simp only [OMA.S_arxiv_2103_06930.classOf, map_pow, ofMul_pow]
      rw [← natCast_zsmul, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one,
        Int.cast_natCast, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have h_smul := Submodule.smul_mem _ (n : ℚ)⁻¹ h_mem
    rwa [h_class, smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at h_smul
