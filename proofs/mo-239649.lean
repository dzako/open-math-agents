import OMAStatements.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hsub : f / g - z = (f - z * g) / g := by
    field_simp [hg]
    <;> ring
  have hgp : 0 < Complex.normSq g := Complex.normSq_pos.mpr hg
  have hzp : 0 < 1 + Complex.normSq z := by
    linarith [Complex.normSq_nonneg z]
  have hfp : 0 < Complex.normSq f + Complex.normSq g := by
    linarith [Complex.normSq_nonneg f]
  have hdp : 0 < 1 + Complex.normSq f / Complex.normSq g := by
    linarith [div_nonneg (Complex.normSq_nonneg f) hgp.le]
  rw [hsub, Complex.normSq_div, Complex.normSq_div]
  field_simp [hgp.ne', hzp.ne', hfp.ne', hdp.ne']
  <;> ring_nf
  <;> field_simp [hfp.ne']
  <;> ring
