import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have htpos : 0 < B / (C*A + 1) := div_pos hB (by positivity)
  set t := B / (C*A + 1) with ht
  have hB' : t * (C*A+1) = B := by rw [ht]; field_simp
  refine ⟨min 1 t, lt_min one_pos htpos, ?_⟩
  have he : 0 < min 1 t := lt_min one_pos htpos
  have h1 : min 1 t ≤ 1 := min_le_left _ _
  have h2 : min 1 t ≤ t := min_le_right _ _
  set e := min 1 t
  have he2 : e^2 ≤ t := by nlinarith
  have hCA : 0 ≤ C*A := mul_nonneg hC hA.le
  have hep : 0 < e^2 := by positivity
  have hBe : B * e^2 = t*(C*A+1)*e^2 := by rw [hB']
  nlinarith [mul_le_mul_of_nonneg_left he2 (mul_nonneg hCA hep.le), mul_pos htpos hep]
