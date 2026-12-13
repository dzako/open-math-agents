import OMAReductions.R_arxiv_2508_16152_R3

open OMA.R_arxiv_2508_16152_R3

theorem OMA.solution : OMA.R_arxiv_2508_16152_R3.H3 := by
  intro shape L M F B r hB hr unit gap near far x hx
  obtain ⟨hl, el, _⟩ := gap 0 le_rfl
  obtain ⟨hu, eu, deficit⟩ := gap x hx.le
  let s := min x r
  have pos : 0 < s := lt_min hx hr
  have scale := (shape x s pos.le ((min_le_right x r).trans unit)
    (min_le_left x r)).trans deficit
  have err : F 0 - F x ≤ B / 200 * s ^ 2 := by
    dsimp only [s]
    rcases le_or_gt x r with h | h
    · rw [min_eq_left h]
      exact (abs_sub_le_iff.mp (near x ⟨hx.le, h⟩)).2
    · rw [min_eq_right h.le]
      exact far x h
  have aux : Real.log (L 0 - B) < Real.log (L x - B) := by
    rw [el, eu]
    linarith [mul_le_mul_of_nonneg_left scale hB.le,
      mul_pos hB (sq_pos_of_pos pos)]
  have high := ((Real.log_lt_log_iff (sub_pos.mpr hl)
    (sub_pos.mpr hu)).mp aux)
  linarith
