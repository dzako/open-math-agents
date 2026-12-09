import OMAStatements.S_mo_238861

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨fun x y => ?_, ?_⟩
  · rw [← neg_sub (f x * g y), ← neg_sub x y, neg_div_neg_eq]
  · have hf' := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    have hg' := hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
    refine ((hf'.mul_const (g a)).sub (hg'.const_mul (f a))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx
    rw [slope_def_field, slope_def_field]
    field_simp
    ring
