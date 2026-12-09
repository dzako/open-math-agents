import OMAStatements.S_mo_129138

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  refine ⟨fun z hz => ?_, fun z w hz hw h => ?_⟩
  · simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  · have hz1 : 1 - z ≠ 0 := by
      intro h0
      have : z = 1 := by linear_combination -h0
      rw [this] at hz
      simp at hz
    have hw1 : 1 - w ≠ 0 := by
      intro h0
      have : w = 1 := by linear_combination -h0
      rw [this] at hw
      simp at hw
    rw [div_eq_div_iff hz1 hw1] at h
    linear_combination h
